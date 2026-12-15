import Submission.Maynard.PrimeDifferenceLimits
import Submission.Maynard.LimitGeometry

/-!
# Dense factorial grids and finite-difference limits

A closed set with a finite-difference property on the factorial grids arising
from the smooth dilates has the corresponding property for *all* real
positions.  Applying this to the proven moving-prime-pair theorem gives an
initial interval of normalized limits of differences of two primes.  These
primes need not be consecutive; this result is not Pintz's gap interval.
-/

open Filter Finset Set Real
open scoped Topology

namespace Maynard.GridGeometry

open Maynard.PrimeDifferenceLimits Maynard.LimitGeometry

/-- Round a nonnegative real position to a multiple of `k!` in grid units. -/
noncomputable def gridRound (k : ℕ) (x : ℝ) (b : ℕ) : ℕ :=
  k.factorial * ⌊x / ((k.factorial : ℝ) * gridStep b)⌋₊

theorem factorial_dvd_gridRound (k : ℕ) (x : ℝ) (b : ℕ) :
    k.factorial ∣ gridRound k x b := dvd_mul_right _ _

/-- Rounding is downward, with error smaller than one factorial-grid mesh. -/
theorem gridRound_bounds (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (b : ℕ) :
    (gridRound k x b : ℝ) * gridStep b ≤ x ∧
    x - (k.factorial : ℝ) * gridStep b < (gridRound k x b : ℝ) * gridStep b := by
  let d : ℝ := (k.factorial : ℝ) * gridStep b
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hd : 0 < d := mul_pos hf (gridStep_pos b)
  have hfloor := Nat.floor_le (div_nonneg hx hd.le)
  have hceil := Nat.lt_floor_add_one (x / d)
  have hlo := mul_le_mul_of_nonneg_right hfloor hd.le
  have hhi := mul_lt_mul_of_pos_right hceil hd
  have he : (x / d) * d = x := by field_simp
  have hsample : (gridRound k x b : ℝ) * gridStep b =
      (⌊x / d⌋₊ : ℝ) * d := by
    dsimp [gridRound, d]
    push_cast
    ring
  rw [hsample]
  rw [he] at hlo hhi
  constructor
  · exact hlo
  · dsimp [d] at *
    nlinarith

/-- Factorial-grid rounding converges to the original position. -/
theorem tendsto_gridRound (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun b : ℕ => (gridRound k x b : ℝ) * gridStep b) atTop (𝓝 x) := by
  have hlow : Tendsto (fun b : ℕ => x - (k.factorial : ℝ) * gridStep b)
      atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_gridStep_zero.const_mul (k.factorial : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · exact Filter.Eventually.of_forall (fun b => (gridRound_bounds k x hx b).2.le)
  · exact Filter.Eventually.of_forall (fun b => (gridRound_bounds k x hx b).1)

/-- Ordered distinct real positions have ordered distinct factorial-grid
roundings once the mesh is sufficiently fine. -/
theorem eventually_gridRound_strictMono {k : ℕ} (β : Fin k → ℝ)
    (hβ0 : ∀ i, 0 ≤ β i) (hβ : StrictMono β) :
    ∀ᶠ b : ℕ in atTop, StrictMono (fun i : Fin k => gridRound k (β i) b) := by
  have hpairs : ∀ᶠ b : ℕ in atTop,
      ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)),
        i < j → gridRound k (β i) b < gridRound k (β j) b := by
    apply (Filter.eventually_all_finset _).2
    intro i hi
    apply (Filter.eventually_all_finset _).2
    intro j hj
    by_cases hij : i < j
    · have h := (tendsto_gridRound k (β i) (hβ0 i)).eventually_lt
        (tendsto_gridRound k (β j) (hβ0 j)) (hβ hij)
      filter_upwards [h] with b hb _
      have hc : (gridRound k (β i) b : ℝ) < gridRound k (β j) b :=
        (mul_lt_mul_iff_of_pos_right (gridStep_pos b)).mp hb
      exact_mod_cast hc
    · exact Filter.Eventually.of_forall (fun _ h => (hij h).elim)
  filter_upwards [hpairs] with b hb i j hij
  exact hb i (Finset.mem_univ _) j (Finset.mem_univ _) hij

/-- A closed-set input only on the countable family of factorial grids.
The quantifiers allow failure on finitely many meshes. -/
def GridDifferenceProperty (S : Set ℝ) (k : ℕ) (η : ℝ) : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ a : Fin k → ℕ,
    StrictMono a → (∀ i, k.factorial ∣ a i) →
    (∀ i, (a i : ℝ) * gridStep b ≤ η) →
    ∃ i j : Fin k, i < j ∧ ((a j : ℝ) - (a i : ℝ)) * gridStep b ∈ S

/-- The grid property extends by rounding, finite pigeonhole, and closedness
to Pintz's finite-difference property for arbitrary real positions. -/
theorem local_differences_of_grid {S : Set ℝ} (hclosed : IsClosed S)
    {k : ℕ} {a η : ℝ} (haη : a ≤ η)
    (hgrid : GridDifferenceProperty S k η) : LocalDifferenceProperty S a k := by
  classical
  intro T hcard hT
  let β : Fin k → ℝ := T.orderEmbOfFin hcard
  have hβmem (i : Fin k) : β i ∈ T := Finset.orderEmbOfFin_mem T hcard i
  have hβ0 (i : Fin k) : 0 ≤ β i := (hT (β i) (hβmem i)).1
  have hβa (i : Fin k) : β i ≤ a := (hT (β i) (hβmem i)).2
  have hβ : StrictMono β := (T.orderEmbOfFin hcard).strictMono
  let round : ℕ → Fin k → ℕ := fun b i => gridRound k (β i) b
  have hmono : ∀ᶠ b : ℕ in atTop, StrictMono (round b) :=
    eventually_gridRound_strictMono β hβ0 hβ
  have hevent : ∀ᶠ b : ℕ in atTop,
      ∃ ij : Fin k × Fin k, ij.1 < ij.2 ∧
        ((round b ij.2 : ℝ) - (round b ij.1 : ℝ)) * gridStep b ∈ S := by
    filter_upwards [hgrid, hmono] with b hb hm
    have hmul : ∀ i, k.factorial ∣ round b i :=
      fun i => factorial_dvd_gridRound k (β i) b
    have hbound : ∀ i, (round b i : ℝ) * gridStep b ≤ η := by
      intro i
      exact ((gridRound_bounds k (β i) (hβ0 i) b).1.trans (hβa i)).trans haη
    obtain ⟨i, j, hij, hmem⟩ := hb (round b) hm hmul hbound
    exact ⟨(i, j), hij, hmem⟩
  obtain ⟨ij, hijfreq⟩ := Filter.frequently_exists.1 hevent.frequently
  obtain ⟨b, hb⟩ := hijfreq.exists
  have hij : ij.1 < ij.2 := hb.1
  obtain ⟨u, hu, huProp⟩ := Filter.extraction_of_frequently_atTop hijfreq
  have hlim : Tendsto (fun b : ℕ =>
      ((round b ij.2 : ℝ) - (round b ij.1 : ℝ)) * gridStep b)
      atTop (𝓝 (β ij.2 - β ij.1)) := by
    have h := (tendsto_gridRound k (β ij.2) (hβ0 ij.2)).sub
      (tendsto_gridRound k (β ij.1) (hβ0 ij.1))
    simpa only [sub_mul] using h
  have hlimu := hlim.comp hu.tendsto_atTop
  have hmem : β ij.2 - β ij.1 ∈ S := by
    apply hclosed.mem_of_tendsto hlimu
    exact Filter.Eventually.of_forall (fun n => (huProp n).2)
  exact ⟨β ij.1, hβmem ij.1, β ij.2, hβmem ij.2, hβ hij, hmem⟩

/-- The unconditional Maynard theorem supplies the grid property for
arbitrary width, for differences of two primes. -/
theorem primeDifference_grid_property (η : ℝ) :
    GridDifferenceProperty primeDifferenceLimitSet 10000 η := by
  apply Filter.Eventually.of_forall
  intro b a hmono hmul hbound
  exact grid_difference_mem_primeDifferenceLimitSet b a hmono hmul

/-- Every 10,000 nonnegative positions in any fixed bounded interval have
a difference that is a limit of normalized differences of two primes. -/
theorem primeDifference_local_differences (a : ℝ) :
    LocalDifferenceProperty primeDifferenceLimitSet a 10000 :=
  local_differences_of_grid isClosed_primeDifferenceLimitSet le_rfl
    (primeDifference_grid_property a)

/-- There is an initial interval of limit points of normalized differences
of two primes.  This does not assert that the primes are consecutive. -/
theorem primeDifference_initial_interval :
    ∃ c : ℝ, 0 < c ∧ Set.Icc 0 c ⊆ primeDifferenceLimitSet :=
  initial_interval_of_local_differences primeDifferenceLimitSet
    isClosed_primeDifferenceLimitSet zero_mem_primeDifferenceLimitSet
    (show (0 : ℝ) < 1 by norm_num) (primeDifference_local_differences 1)

/-- Explicit sequence form of the nonconsecutive prime-difference result. -/
theorem primeDifference_initial_subsequences :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ p q : ℕ → ℕ, StrictMono p ∧
        (∀ i, (p i).Prime ∧ (q i).Prime ∧ p i < q i) ∧
        Tendsto (fun i => ((q i - p i : ℕ) : ℝ) / Real.log (p i : ℝ))
          atTop (𝓝 C) := by
  obtain ⟨c, hc, hset⟩ := primeDifference_initial_interval
  refine ⟨c, hc, ?_⟩
  intro C hC hCc
  obtain ⟨p, q, hpmono, hprime, hlim⟩ :=
    sequence_of_mem_primeDifferenceLimitSet (hset ⟨hC, hCc⟩)
  exact ⟨p, q, hpmono, hprime, hlim⟩

#print axioms gridRound_bounds
#print axioms tendsto_gridRound
#print axioms eventually_gridRound_strictMono
#print axioms local_differences_of_grid
#print axioms primeDifference_local_differences
#print axioms primeDifference_initial_interval
#print axioms primeDifference_initial_subsequences

end Maynard.GridGeometry
