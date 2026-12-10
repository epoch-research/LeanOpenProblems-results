import Submission.Graph.UpperTransferDensity

/-!
# Two-hub upper transfer

The only non-elementary path input to `upper_B_of_cleanForcing` is the stated
`CleanForcing` contract for positive complete bipartite inputs. The proof itself
imports neither `GoodPaths` nor `RichAssembly`.

The stronger helper `UpperTransfer.upper_of_clean` needs cleaning only for the
single complete bipartite graph with both parts of size `|J| + 1`.
`upper_B_one` is unconditional: length-three paths already have the required
bounded length-one segments.

Connectedness aligns the auxiliary copy's specified bipartition, up to swapping
the two distinct hubs. The proofs actually work without the additional
assumption that the connected input has an edge.
-/
namespace Erdos571Proof

open SimpleGraph

namespace UpperTransfer

/-- Finite almost-regular forcing, conditional only on a clean reservoir for
one complete two-hub supergraph of the input. -/
theorem almost_regular_forcing {U : Type*} [Fintype U] {J : SimpleGraph U}
    (hJ : J.Connected) (c : J.Coloring (Fin 2)) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hupper : Upper J (1 + x))
    (hclean : CleanForcing (TwoHubComplete (Fintype.card U + 1)
      (Fintype.card U + 1) k) k) :
    ∀ K : ℕ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 0 < n → ∀ G : SimpleGraph (Fin n), ∀ _ : DecidableRel G.Adj,
        G.maxDegree ≤ K * G.minDegree →
        C * (n : ℝ) ^ (1 / ((k : ℝ) + 1 - x)) ≤ (G.minDegree : ℝ) →
        (B J c k).IsContained G := by
  classical
  obtain ⟨CJ, hCJ, hbound⟩ := uniform_bound hupper
  intro K hK
  obtain ⟨M, d₀, ε, hM, hd₀, hε, hreservoir⟩ := hclean K hK
  let a : ℝ := (k : ℝ) + 1 - x
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < a := by dsimp [a]; linarith only [hkR, hx1]
  let D : ℝ := (loss k M : ℝ) * CJ * ((2 * K : ℕ) : ℝ) ^ (1 + x)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨C, hC, hthreshold⟩ := density_threshold ha hε hD
    (show (1 : ℝ) ≤ d₀ by exact_mod_cast hd₀) (1 + x)
  refine ⟨C, hC, ?_⟩
  intro n hn G inst hratio hdensity
  let : DecidableRel G.Adj := inst
  by_contra hnot
  have hfree : (B J c k).Free G := hnot
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hmin₀, hstrict⟩ := hthreshold (n : ℝ) (G.minDegree : ℝ) hn1 hdensity
  have hmin₀Nat : d₀ ≤ G.minDegree := by exact_mod_cast hmin₀
  have hminpos : 0 < G.minDegree := lt_of_lt_of_le (by omega) hmin₀Nat
  have hmax : ∀ v, G.degree v ≤ K * G.minDegree :=
    fun v => (G.degree_le_maxDegree v).trans hratio
  have hfreeComplete : (TwoHubComplete (Fintype.card U + 1)
      (Fintype.card U + 1) k).Free G :=
    fun hc => hfree ((B_isContained_complete J c k).trans hc)
  have hpaths := hreservoir n G.minDegree hmin₀Nat G inst G.minDegree_le_degree
    hmax hfreeComplete
  have hb := reservoir_bound hJ c hk hx0 hCJ hε hbound hn hminpos G hmax hfree hpaths
  have hexp : a + (1 + x) = ((k + 2 : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
  rw [hexp, Real.rpow_natCast] at hstrict
  exact (not_lt_of_ge hb) hstrict

/-- Global upper transfer, needing cleaning only for one positive complete
bipartite supergraph. Almost-regularization supplies the passage to all hosts. -/
theorem upper_of_clean {U : Type*} [Fintype U] {J : SimpleGraph U}
    (hJ : J.Connected) (c : J.Coloring (Fin 2)) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hupper : Upper J (1 + x))
    (hclean : CleanForcing (TwoHubComplete (Fintype.card U + 1)
      (Fintype.card U + 1) k) k) :
    Upper (B J c k) (1 + 1 / ((k : ℝ) + 1 - x)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < (k : ℝ) + 1 - x := by linarith only [hkR, hx1]
  exact extremal_isBigO_of_almost_regular_forcing (B J c k) (one_div_pos.mpr ha)
    (almost_regular_forcing hJ c hk hx0 hx1 hupper hclean)

end UpperTransfer

/-- **Conditional two-hub upper transfer for `k ≥ 2`.**
All finite connected specified bipartite inputs are allowed; in particular this
includes the required class of inputs with at least one edge. The sole cleaning
hypothesis is exactly `CleanForcing` for positive complete bipartite inputs. -/
theorem upper_B_of_cleanForcing {U : Type*} [Fintype U] {J : SimpleGraph U}
    (hJ : J.Connected) (c : J.Coloring (Fin 2)) {k : ℕ} (hk : 2 ≤ k)
    (hclean : ∀ s t : ℕ, 0 < s → 0 < t → CleanForcing (TwoHubComplete s t k) k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hupper : Upper J (1 + x)) :
    Upper (B J c k) (1 + 1 / ((k : ℝ) + 1 - x)) :=
  UpperTransfer.upper_of_clean hJ c (by omega) hx0 hx1 hupper
    (hclean (Fintype.card U + 1) (Fintype.card U + 1) (by omega) (by omega))

/-- **Unconditional length-one two-hub transfer.** No cleaning or rich-pair
forcing hypothesis is needed: the reservoir consists of simple length-three paths. -/
theorem upper_B_one {U : Type*} [Fintype U] {J : SimpleGraph U}
    (hJ : J.Connected) (c : J.Coloring (Fin 2))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hupper : Upper J (1 + x)) :
    Upper (B J c 1) (1 + 1 / (2 - x)) := by
  simpa only [Nat.cast_one, one_add_one_eq_two] using
    UpperTransfer.upper_of_clean hJ c (k := 1) le_rfl hx0 hx1 hupper
      (UpperTransfer.clean_one _)

/-- A single interface including the unconditional `k = 1` case. -/
theorem upper_B_transfer {U : Type*} [Fintype U] {J : SimpleGraph U}
    (hJ : J.Connected) (c : J.Coloring (Fin 2)) {k : ℕ} (hk : 1 ≤ k)
    (hclean : 2 ≤ k → ∀ s t : ℕ, 0 < s → 0 < t → CleanForcing (TwoHubComplete s t k) k)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hupper : Upper J (1 + x)) :
    Upper (B J c k) (1 + 1 / ((k : ℝ) + 1 - x)) := by
  by_cases hk2 : 2 ≤ k
  · exact upper_B_of_cleanForcing hJ c hk2 (hclean hk2) hx0 hx1 hupper
  · have he : k = 1 := by omega
    subst k
    simpa only [Nat.cast_one, one_add_one_eq_two] using upper_B_one hJ c hx0 hx1 hupper

end Erdos571Proof
