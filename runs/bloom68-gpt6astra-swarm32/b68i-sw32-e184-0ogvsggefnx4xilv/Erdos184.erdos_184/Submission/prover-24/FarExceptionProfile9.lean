import Submission.FarExceptionPartition9
import Submission.OwnedSpokeProfile4

/-!
# Quartic profile of the actual reverse far-exception direction

The graph and packets are those of `FarExceptionPartition9`: thresholds use the
ORIGINAL graph `G`, whereas outgoing neighbors use the ACTUALLY ELIGIBLE graph
`B ≤ G`.  At the concrete scales `D j = DegreeGapProfile.degreeScale (index j)`,
the sum of fourth powers of the binary bit lengths of the actual exceptional
outdegrees is at most `(6561 / 8) * Fintype.card V`.

The assignment `index` is arbitrary, so canonical, shifted, and swapped scale
indices are all permitted.  Neither a positive rank gap nor monotonicity of the
scale assignment is needed for this profile estimate.  Directed subrelations
of the original exception direction inherit the same bound.  No graph
partition, scale arithmetic, or decomposition-existence theorem is duplicated.
-/

open scoped BigOperators

noncomputable section

namespace FarExceptionProfile9

open FarExceptionPartition9
open DegreeGapProfile (degreeScale)

variable {V : Type*} [Fintype V]

open Classical in
/-- Any counts dominated by the original large-packet union have a uniform linear
quartic charge.  The finite rank set need not cover all ranks for this version. -/
theorem dominated_largePacket_profile_le_bins (G : SimpleGraph V) (ρ : V → ℕ)
    (index : ℕ → ℕ) (h : ℕ) (I : Finset ℕ) (d : V → ℕ)
    (hdegree : ∀ v, G.degree v ≤ degreeScale (index (ρ v)))
    (hd : ∀ v, d v ≤ ∑ j ∈ I, largePacket G ρ (fun j ↦ degreeScale (index j)) h j v) :
    (∑ v : V, (Nat.size (d v) : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * ∑ j ∈ I, ((bin ρ j).card : ℝ) := by
  exact OwnedSpokeProfile4.dominated_scale_packet_profile I Finset.univ index
    (fun j ↦ (bin ρ j).card) (largePacket G ρ (fun j ↦ degreeScale (index j)) h) d
    (fun j _ v _ ↦ largePacket_zero_or_large G ρ (fun j ↦ degreeScale (index j)) h j v)
    (fun j _ ↦ largePacket_mass_le G ρ (fun j ↦ degreeScale (index j)) hdegree h j)
    (fun v _ ↦ hd v)

open Classical in
/-- Arbitrary finite-index packet domination gives a bound by the ambient order.
In particular, no external bin-mass or packet-threshold hypothesis is needed. -/
theorem dominated_largePacket_profile (G : SimpleGraph V) (ρ : V → ℕ)
    (index : ℕ → ℕ) (h : ℕ) (I : Finset ℕ) (d : V → ℕ)
    (hdegree : ∀ v, G.degree v ≤ degreeScale (index (ρ v)))
    (hd : ∀ v, d v ≤ ∑ j ∈ I, largePacket G ρ (fun j ↦ degreeScale (index j)) h j v) :
    (∑ v : V, (Nat.size (d v) : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * Fintype.card V := by
  refine (dominated_largePacket_profile_le_bins G ρ index h I d hdegree hd).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 6561 / 8)
  exact_mod_cast sum_card_bin_le ρ I

open Classical in
/-- The ACTUAL exceptional outdegree has the packet-bin profile bound whenever
`I` covers the frozen ranks.  The large packets themselves are original, not residual. -/
theorem exception_outdegree_profile_le_bins {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (index : ℕ → ℕ) (h : ℕ) (I : Finset ℕ) (hI : ∀ v, ρ v ∈ I)
    (hdegree : ∀ v, G.degree v ≤ degreeScale (index (ρ v))) :
    (∑ v : V, (Nat.size
      (exceptionOutNeighbors G B ρ (fun j ↦ degreeScale (index j)) h v).card : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * ∑ j ∈ I, ((bin ρ j).card : ℝ) := by
  exact dominated_largePacket_profile_le_bins G ρ index h I
    (fun v ↦ (exceptionOutNeighbors G B ρ (fun j ↦ degreeScale (index j)) h v).card)
    hdegree (exception_outdegree_le hBG ρ (fun j ↦ degreeScale (index j)) h I hI)

open Classical in
/-- Linear quartic profile of the genuine high-to-low exception direction, using
any finite cover of the ranks and any assignment of the concrete scale indices. -/
theorem exception_outdegree_profile {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (index : ℕ → ℕ) (h : ℕ) (I : Finset ℕ) (hI : ∀ v, ρ v ∈ I)
    (hdegree : ∀ v, G.degree v ≤ degreeScale (index (ρ v))) :
    (∑ v : V, (Nat.size
      (exceptionOutNeighbors G B ρ (fun j ↦ degreeScale (index j)) h v).card : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * Fintype.card V := by
  exact dominated_largePacket_profile G ρ index h I
    (fun v ↦ (exceptionOutNeighbors G B ρ (fun j ↦ degreeScale (index j)) h v).card)
    hdegree (exception_outdegree_le hBG ρ (fun j ↦ degreeScale (index j)) h I hI)

open Classical in
/-- Canonical finite-rank-set convenience: only the intended graph inclusion and
original degree cap remain as hypotheses.  This also allows `h = 0` and empty `V`. -/
theorem exception_outdegree_profile_ranks {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (index : ℕ → ℕ) (h : ℕ)
    (hdegree : ∀ v, G.degree v ≤ degreeScale (index (ρ v))) :
    (∑ v : V, (Nat.size
      (exceptionOutNeighbors G B ρ (fun j ↦ degreeScale (index j)) h v).card : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * Fintype.card V :=
  exception_outdegree_profile hBG ρ index h (ranks ρ) (rank_mem_ranks ρ) hdegree

open Classical in
/-- The canonical unshifted scales are the special case `index = id`. -/
theorem exception_outdegree_profile_degreeScale {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (h : ℕ) (hdegree : ∀ v, G.degree v ≤ degreeScale (ρ v)) :
    (∑ v : V, (Nat.size (exceptionOutNeighbors G B ρ degreeScale h v).card : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * Fintype.card V :=
  exception_outdegree_profile_ranks hBG ρ id h hdegree

/-- Restricting eligible edges cannot increase the profile.  All thresholds remain
frozen in `G`; no degree bound or scale assumption is needed for monotonicity. -/
theorem exception_outdegree_profile_mono (G : SimpleGraph V) {B B' : SimpleGraph V}
    (hBB : B ≤ B') (ρ : V → ℕ) (D : ℕ → ℕ) (h : ℕ) :
    (∑ v : V, (Nat.size (exceptionOutNeighbors G B ρ D h v).card : ℝ) ^ 4) ≤
      ∑ v : V, (Nat.size (exceptionOutNeighbors G B' ρ D h v).card : ℝ) ^ 4 := by
  apply OwnedSpokeProfile4.profile_mono
  intro v _
  exact Finset.card_le_card (exceptionOutNeighbors_mono G hBB ρ D h v)

open Classical in
/-- Any directed subrelation has no larger actual outdegree profile than the
exception direction.  No symmetry, completeness, or positive gap is assumed. -/
theorem residual_exception_profile_le (G B : SimpleGraph V) (ρ : V → ℕ)
    (D : ℕ → ℕ) (h : ℕ) (R : V → V → Prop)
    (hR : ∀ v u, R v u → exceptionDir G B ρ D h v u) :
    (∑ v : V, (Nat.size (Finset.univ.filter (R v)).card : ℝ) ^ 4) ≤
      ∑ v : V, (Nat.size (exceptionOutNeighbors G B ρ D h v).card : ℝ) ^ 4 := by
  apply OwnedSpokeProfile4.profile_mono
  intro v _
  apply Finset.card_le_card
  intro u hu
  exact (mem_exceptionOutNeighbors G B ρ D h v u).2 (hR v u (Finset.mem_filter.mp hu).2)

open Classical in
/-- Every monotone directed residual of the actual exception relation inherits
the same linear quartic profile, with an arbitrary finite cover of the ranks. -/
theorem residual_exception_outdegree_profile {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (index : ℕ → ℕ) (h : ℕ) (I : Finset ℕ) (hI : ∀ v, ρ v ∈ I)
    (hdegree : ∀ v, G.degree v ≤ degreeScale (index (ρ v)))
    (R : V → V → Prop)
    (hR : ∀ v u, R v u → exceptionDir G B ρ (fun j ↦ degreeScale (index j)) h v u) :
    (∑ v : V, (Nat.size (Finset.univ.filter (R v)).card : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * Fintype.card V :=
  (residual_exception_profile_le G B ρ (fun j ↦ degreeScale (index j)) h R hR).trans
    (exception_outdegree_profile hBG ρ index h I hI hdegree)

open Classical in
/-- Canonical-rank-set form for a directed residual of the actual exception relation. -/
theorem residual_exception_outdegree_profile_ranks {G B : SimpleGraph V} (hBG : B ≤ G)
    (ρ : V → ℕ) (index : ℕ → ℕ) (h : ℕ)
    (hdegree : ∀ v, G.degree v ≤ degreeScale (index (ρ v)))
    (R : V → V → Prop)
    (hR : ∀ v u, R v u → exceptionDir G B ρ (fun j ↦ degreeScale (index j)) h v u) :
    (∑ v : V, (Nat.size (Finset.univ.filter (R v)).card : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * Fintype.card V :=
  residual_exception_outdegree_profile hBG ρ index h (ranks ρ) (rank_mem_ranks ρ)
    hdegree R hR

end FarExceptionProfile9
