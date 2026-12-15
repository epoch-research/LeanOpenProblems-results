import Submission.Maynard.GeneralUniform
import Submission.Maynard.SparsePintz
import Submission.Maynard.SmoothDilates
import Submission.Maynard.GridGeometry

/-!
# Dimension-independent short-window consequences

A uniform short-window consecutive tuple theorem yields a local finite-
difference property for normalized consecutive-gap limits, and specializes
to qualitative fixed-tuple DHL*.  The statements here are generic in the
dimension and in the positive window; the uniform arithmetic input remains
an explicit hypothesis.  No unrestricted moving-tuple conclusion is asserted.
-/

open Filter Finset Set Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.GeneralShortGeometry

open Maynard.GrowingWheel Maynard.SeparatedLocal Maynard.SmoothDilates
open Maynard.PrimeDifferenceLimits Maynard.GridGeometry Maynard.LimitGeometry
open Maynard.SparsePintz Maynard.WeightedPintz GPY.SelbergBridge

/-- The exact uniform short-window property used by the geometric transfer. -/
def UniformShortProperty (k : ℕ) (η : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a : Fin k → ℕ,
    SeparatesDifferences a (wheel X) → Function.Injective a →
    Admissible (Finset.univ.image a) →
    (tupleWidth a : ℝ) ≤ η * Real.log (X : ℝ) →
    ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin k, a i < a j ∧
      (n + a i).Prime ∧ (n + a j).Prime ∧
      ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime

/-- On a tower scale, a bounded grid tuple has the corresponding logarithmic
width. -/
theorem tower_dilated_width_le {k : ℕ} (hk : 0 < k)
    (b t : ℕ) (a : Fin k → ℕ) (η : ℝ)
    (hbt : b ≤ t) (hX : 2 ≤ tower t)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ η) :
    (tupleWidth (fun i => a i * twoDilate b (tower t)) : ℝ) ≤
      η * Real.log (tower t : ℝ) := by
  classical
  let h : Fin k → ℕ := fun i => a i * twoDilate b (tower t)
  have hlog : 0 < Real.log (tower t : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < tower t by omega))
  have hnorm (i : Fin k) : (h i : ℝ) / Real.log (tower t : ℝ) =
      (a i : ℝ) * gridStep b := by
    dsimp [h]
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio hbt]
  have hnonempty : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin k)) hnonempty h
  have hbound : (h i : ℝ) ≤ η * Real.log (tower t : ℝ) := by
    apply (div_le_iff₀ hlog).mp
    rw [hnorm]
    exact hgrid i
  have heq : tupleWidth h = h i := hmax
  change (tupleWidth h : ℝ) ≤ η * Real.log (tower t : ℝ)
  rw [heq]
  exact hbound

/-- Every fixed factorial-grid tuple in a uniform short window has
consecutive prime entries on every sufficiently large tower scale. -/
theorem eventually_sparse_grid_consecutive {k : ℕ} (hk : 0 < k)
    {η : ℝ} (hu : UniformShortProperty k η)
    (b : ℕ) (a : Fin k → ℕ) (hmono : StrictMono a)
    (hmul : ∀ i, Nat.factorial k ∣ a i)
    (hgrid : ∀ i, (a i : ℝ) * gridStep b ≤ η) :
    ∀ᶠ t : ℕ in atTop, ∃ i j : Fin k, i < j ∧ ∃ n : ℕ,
      tower t ≤ n ∧ n ≤ 2 * tower t ∧
      a i * twoDilate b (tower t) < a j * twoDilate b (tower t) ∧
      (n + a i * twoDilate b (tower t)).Prime ∧
      (n + a j * twoDilate b (tower t)).Prime ∧
      ∀ r : ℕ, n + a i * twoDilate b (tower t) < r →
        r < n + a j * twoDilate b (tower t) → ¬ r.Prime := by
  let h : ℕ → Fin k → ℕ := fun X i => a i * twoDilate b X
  have hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X) :=
    eventually_separates_dilates a hmono.injective (twoDilate b)
      (eventually_twoDilate_support b)
  have hu' := tendsto_tower.eventually hu
  have hs := tendsto_tower.eventually hsep
  filter_upwards [hu', hs, eventually_ge_atTop b,
    tendsto_tower.eventually_ge_atTop 2] with t huX hsX ht hX
  have hinj : Function.Injective (h (tower t)) := by
    intro i j hij
    apply hmono.injective
    exact Nat.mul_right_cancel (twoDilate_pos b (tower t)) hij
  have hadm : Admissible (Finset.univ.image (h (tower t))) :=
    dilates_admissible a hmono.injective hmul (twoDilate_pos b (tower t))
  have hw := tower_dilated_width_le hk b t a η ht hX hgrid
  obtain ⟨n, hn, i, j, hij, hp, hq, hvoid⟩ := huX (h (tower t)) hsX hinj hadm hw
  have hindices : i < j := by
    have hcoeff : a i < a j := (Nat.mul_lt_mul_right (twoDilate_pos b (tower t))).mp hij
    exact (hmono.lt_iff_lt).1 hcoeff
  exact ⟨i, j, hindices, n, (Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2,
    hij, hp, hq, hvoid⟩

/-- Uniform short-window supply implies the grid property for actual
consecutive normalized prime-gap limits. -/
theorem gap_grid_property {k : ℕ} (hk : 0 < k) {η : ℝ}
    (hu : UniformShortProperty k η) :
    GridDifferenceProperty Erdos5.limitPointSet k η := by
  apply Filter.Eventually.of_forall
  intro b a hmono hmul hbound
  have hfreq0 := (eventually_sparse_grid_consecutive hk hu b a hmono hmul hbound).frequently
  have hfreq1 : ∃ᶠ t : ℕ in atTop,
      ∃ ij : Fin k × Fin k, ij.1 < ij.2 ∧ ∃ n : ℕ,
        tower t ≤ n ∧ n ≤ 2 * tower t ∧
        a ij.1 * twoDilate b (tower t) < a ij.2 * twoDilate b (tower t) ∧
        (n + a ij.1 * twoDilate b (tower t)).Prime ∧
        (n + a ij.2 * twoDilate b (tower t)).Prime ∧
        ∀ r : ℕ, n + a ij.1 * twoDilate b (tower t) < r →
          r < n + a ij.2 * twoDilate b (tower t) → ¬ r.Prime := by
    apply hfreq0.mono
    intro t ht
    obtain ⟨i, j, hij, hn⟩ := ht
    exact ⟨(i, j), hij, hn⟩
  obtain ⟨ij, hijfreq⟩ := Filter.frequently_exists.1 hfreq1
  obtain ⟨t, ht⟩ := hijfreq.exists
  have hij : ij.1 < ij.2 := ht.1
  have hfreq := hijfreq.mono (fun _ hh => hh.2)
  have hratio (i : Fin k) : Tendsto (fun t : ℕ =>
      ((a i * twoDilate b (tower t) : ℕ) : ℝ) / Real.log (tower t : ℝ))
      atTop (𝓝 ((a i : ℝ) * gridStep b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    rw [Nat.cast_mul, mul_div_assoc, twoDilate_tower_ratio ht]
  have hsize : ∀ᶠ t : ℕ in atTop, a ij.1 * twoDilate b (tower t) ≤ tower t := by
    have hh := eventually_dilates_le_scale a (twoDilate b) ((Real.log 2)⁻¹)
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num))) (eventually_twoDilate_size b)
    exact (tendsto_tower.eventually hh).mono (fun t ht => ht ij.1)
  have hmem := cluster_of_scaled_moving_endpoints tendsto_tower (hratio ij.1)
    (hratio ij.2) hsize hfreq
  exact ⟨ij.1, ij.2, hij, by simpa only [sub_mul] using hmem⟩

/-- The corresponding local finite-difference property, in any dimension. -/
theorem gap_local_differences {k : ℕ} (hk : 0 < k) {η : ℝ}
    (hu : UniformShortProperty k η) (a : ℝ) (ha : a ≤ η) :
    LocalDifferenceProperty Erdos5.limitPointSet a k :=
  local_differences_of_grid isClosed_setOfPred_clusterPt ha (gap_grid_property hk hu)

/-- A fixed admissible tuple is eventually short and wheel-separated, so
uniform short-window supply gives consecutive prime entries at every
sufficiently large dyadic scale. -/
theorem eventually_fixed_tuple_consecutive {k : ℕ} {η : ℝ} (hη : 0 < η)
    (hu : UniformShortProperty k η) (a : Fin k → ℕ)
    (hinj : Function.Injective a) (hadm : Admissible (Finset.univ.image a)) :
    ∀ᶠ X : ℕ in atTop, ∃ n ∈ Finset.Ioc X (2 * X), ∃ i j : Fin k,
      a i < a j ∧ (n + a i).Prime ∧ (n + a j).Prime ∧
      ∀ r : ℕ, n + a i < r → r < n + a j → ¬ r.Prime := by
  let H := tupleWidth a
  have hbound : ∀ i, a i ≤ H := tuple_le_width a
  have hsep := eventually_separates_fixed a hinj hbound
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth a : ℝ) ≤ η * Real.log (X : ℝ) := by
    filter_upwards [hlog.eventually_ge_atTop ((H : ℝ) / η)] with X hX
    have h := (div_le_iff₀ hη).mp hX
    change (H : ℝ) ≤ η * Real.log (X : ℝ)
    simpa only [mul_comm] using h
  filter_upwards [hu, hsep, hwidth] with X huX hs hw
  exact huX a hs hinj hadm hw

/-- Set form of the qualitative fixed-tuple DHL* consequence. -/
theorem dhl_star_of_uniform {k : ℕ} {η : ℝ} (hη : 0 < η)
    (hu : UniformShortProperty k η) (S : Finset ℕ) (hcard : S.card = k)
    (hadm : Admissible S) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ a ∈ S, ∃ b ∈ S,
      a < b ∧ (n + a).Prime ∧ (n + b).Prime ∧
      ∀ r : ℕ, n + a < r → r < n + b → ¬ r.Prime := by
  classical
  let e : Fin k ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let a : Fin k → ℕ := fun i => (e i).1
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
    ((eventually_fixed_tuple_consecutive hη hu a hinj hadm').and
      (eventually_ge_atTop N)).exists
  exact ⟨n, hX.trans (Finset.mem_Ioc.mp hn).1.le, a i, (e i).2, a j, (e j).2,
    hij, hp, hq, hvoid⟩

#print axioms tower_dilated_width_le
#print axioms gap_grid_property
#print axioms gap_local_differences
#print axioms eventually_fixed_tuple_consecutive
#print axioms dhl_star_of_uniform

end Maynard.GeneralShortGeometry
