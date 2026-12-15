import Submission.AgentP_Stages
import Submission.AgentA_Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# From marked-stage collision estimates to an all-scale Sidon witness

This is a deterministic deletion and interpolation theorem.  Its hypotheses
on a raw family are **not** asserted to hold for a prime-log construction.
In particular, the collision-count estimate is a hypothesis.  The results are
independent of `Submission.Spec` and include repeated summands.
-/

open Filter Asymptotics MeasureTheory

namespace AgentAK

/-- The whole set obtained by the one-endpoint-per-conflict deletion. -/
noncomputable def deletedUnion (raw : ℕ → Finset ℕ) : Set ℕ :=
  ⋃ i, (AgentP.conflictFreeStage raw i : Set ℕ)

/-- The marker condition used in `AgentP` records the unordered pair of
stage indices in every two-sum. -/
def StageCategories (raw : ℕ → Finset ℕ) : Prop :=
  ∀ i k j l, ∀ a ∈ raw i, ∀ c ∈ raw k,
    ∀ b ∈ raw j, ∀ d ∈ raw l,
      a+c=b+d → (i=j ∧ k=l) ∨ (i=l ∧ k=j)

/-- A retained stage is counted completely once its positive entries fit
within the cutoff. No stage-disjointness assumption is needed here. -/
theorem deletedStage_card_le_count (raw : ℕ → Finset ℕ) (i N : ℕ)
    (hbound : ∀ x ∈ raw i, 1 ≤ x ∧ x ≤ N) :
    (AgentP.conflictFreeStage raw i).card ≤
      (Set.Icc 1 N ∩ deletedUnion raw).ncard := by
  have hsub : (AgentP.conflictFreeStage raw i : Set ℕ) ⊆
      Set.Icc 1 N ∩ deletedUnion raw := by
    intro x hx
    have hxraw := AgentP.conflictFreeStage_subset raw i hx
    exact ⟨hbound x hxraw, Set.mem_iUnion.mpr ⟨i, hx⟩⟩
  have hfinite : (Set.Icc 1 N ∩ deletedUnion raw).Finite :=
    (Set.finite_Icc 1 N).subset Set.inter_subset_left
  have hh := Set.ncard_le_ncard hsub hfinite
  simpa only [Set.ncard_coe_finset] using hh

/-- If at most half the raw vertices are charged as conflict edges, at
least half the stage survives; no probabilistic independence is assumed. -/
theorem half_raw_le_twice_survivors (raw : ℕ → Finset ℕ) (i : ℕ)
    (hedges : 2 * (AgentP.conflictPairs raw i).card ≤ (raw i).card) :
    (raw i).card ≤ 2 * (AgentP.conflictFreeStage raw i).card := by
  have hh := AgentP.conflictFreeStage_card raw i
  omega

/-- General all-scale finite-stage handoff for any pair of natural powers.
The analytic work is concentrated in the displayed stage-supply hypothesis:
for each large cutoff there must be a *completed* stage with enough raw
points and at most half as many conflicting edges. -/
theorem deletion_all_scale_power
    (raw : ℕ → Finset ℕ) (p q N₀ : ℕ)
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : StageCategories raw)
    (hsupply : ∀ N ≥ N₀, ∃ i,
      (∀ x ∈ raw i, 1 ≤ x ∧ x ≤ N) ∧
      2 * (AgentP.conflictPairs raw i).card ≤ (raw i).card ∧
      2^q * N^p ≤ (raw i).card^q) :
    IsSidon (deletedUnion raw) ∧
      ∀ N ≥ N₀, N^p ≤ (Set.Icc 1 N ∩ deletedUnion raw).ncard^q := by
  constructor
  · exact AgentP.conflictDeletion_global_sidon raw hsid hcat
  · intro N hN
    obtain ⟨i, hbound, hconf, hsize⟩ := hsupply N hN
    have hhalf := half_raw_le_twice_survivors raw i hconf
    have hcount := deletedStage_card_le_count raw i N hbound
    have hpow := Nat.pow_le_pow_left (hhalf.trans (Nat.mul_le_mul_left 2 hcount)) q
    rw [Nat.mul_pow] at hpow
    have h2 : 0 < 2^q := pow_pos (by norm_num) _
    exact Nat.le_of_mul_le_mul_left (hsize.trans hpow) h2

/-- A strictly increasing sequence of natural cutoffs has a completed stage
immediately below every later cutoff. -/
theorem exists_completed_stage {R : ℕ → ℕ} (hR : StrictMono R)
    (start N : ℕ) (hN : R start ≤ N) :
    ∃ i, start ≤ i ∧ R i ≤ N ∧ N < R (i+1) := by
  classical
  have hex : ∃ i, N < R i := ⟨N+1, by
    have hh := hR.id_le (N+1)
    change N+1 ≤ R (N+1) at hh
    omega⟩
  let k := Nat.find hex
  have hk : N < R k := Nat.find_spec hex
  have hstart : start < k := by
    by_contra hn
    have := hR.monotone (Nat.le_of_not_gt hn)
    omega
  have hk0 : 0 < k := by omega
  let i := k-1
  have hisucc : i+1 = k := by dsimp [i]; omega
  have hi_lt : i < k := by dsimp [i]; omega
  have hi : R i ≤ N := by
    have hn := Nat.find_min hex hi_lt
    exact Nat.le_of_not_gt hn
  exact ⟨i, by omega, hi, by rw [hisucc]; exact hk⟩

/-- The explicit guarded endpoint for precision `5 i²`, with `i` guard
blocks of factor 4. -/
def threeEighthsCutoff (i : ℕ) : ℕ := 2^(5*i^2+2*i)

/-- A convenient integer lower bound for a raw stage.  It is only used for
large `i`, where subtraction is exact. -/
def threeEighthsPopulation (i : ℕ) : ℕ := 2^(2*i^2-i)

lemma threeEighthsCutoff_strictMono : StrictMono threeEighthsCutoff := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold threeEighthsCutoff
  apply Nat.pow_lt_pow_right (by norm_num)
  nlinarith

/-- Explicit endpoint calculation.  Quadratic slack pays for the next
stage, guard bits, and a factor 2 lost by deletion. -/
theorem threeEighths_endpoint (i : ℕ) (hi : 50 ≤ i) :
    2^8 * (threeEighthsCutoff (i+1))^3 ≤ (threeEighthsPopulation i)^8 := by
  unfold threeEighthsCutoff threeEighthsPopulation
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have hi2 : i ≤ 2*i^2 := by nlinarith
  have hsub : 2*i^2-i+i = 2*i^2 := Nat.sub_add_cancel hi2
  have hprod := Nat.mul_le_mul_left i hi
  nlinarith

/-- The explicit polynomial conclusion implies the real-power form used by
`IsBigO`.  No existence claim is made here. -/
theorem cubic_eighths_to_bigO (A : Set ℕ) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, N^3 ≤ (Set.Icc 1 N ∩ A).ncard^8) :
    (fun N : ℕ => (N : ℝ)^((3 : ℝ)/8)) =O[atTop] Erdos39AgentA.counting A := by
  apply (Erdos39AgentA.isBigO_counting_iff _ _).2
  refine ⟨1, by norm_num, N₀, ?_⟩
  intro N hN
  have hcast : (N : ℝ)^3 ≤ Erdos39AgentA.counting A N ^ (8 : ℕ) := by
    change (N : ℝ)^3 ≤ (((Set.Icc 1 N ∩ A).ncard : ℝ)^8)
    exact_mod_cast h N hN
  have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (N : ℝ)^3) hcast
    (by norm_num : (0 : ℝ) ≤ 1/8)
  have hleft : ((N : ℝ)^3)^((1 : ℝ)/8) = (N : ℝ)^((3 : ℝ)/8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hright : (Erdos39AgentA.counting A N ^ (8 : ℕ))^((1 : ℝ)/8) =
      Erdos39AgentA.counting A N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Erdos39AgentA.counting_nonneg _ _)]
    norm_num
  rw [hleft, hright] at hp
  simpa only [one_mul] using hp

/-- A single infinite Sidon set with an exact `3/8` all-scale power bound,
provided that the displayed raw-stage sizes and collision estimates hold
for every sufficiently large stage. The only conditional part is the
existence of a raw family satisfying those concrete hypotheses. -/
theorem deletedUnion_threeEighths
    (raw : ℕ → Finset ℕ) (start : ℕ)
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : StageCategories raw)
    (hbound : ∀ i x, x ∈ raw i → 1 ≤ x ∧ x ≤ threeEighthsCutoff i)
    (hpopulation : ∀ i ≥ start, threeEighthsPopulation i ≤ (raw i).card)
    (hcollision : ∀ i ≥ start,
      2 * (AgentP.conflictPairs raw i).card ≤ (raw i).card) :
    (deletedUnion raw).Infinite ∧ IsSidon (deletedUnion raw) ∧
      ∀ N ≥ threeEighthsCutoff (max start 50),
        N^3 ≤ (Set.Icc 1 N ∩ deletedUnion raw).ncard^8 := by
  let N₀ := threeEighthsCutoff (max start 50)
  have hresult := deletion_all_scale_power raw 3 8 N₀ hsid hcat (by
    intro N hN
    obtain ⟨i, hi, hlow, hupp⟩ :=
      exists_completed_stage threeEighthsCutoff_strictMono (max start 50) N hN
    have histart : start ≤ i := le_trans (le_max_left _ _) hi
    have hi50 : 50 ≤ i := le_trans (le_max_right _ _) hi
    refine ⟨i, ?_, hcollision i histart, ?_⟩
    · intro x hx
      have hh := hbound i x hx
      exact ⟨hh.1, hh.2.trans hlow⟩
    · calc
        2^8 * N^3 ≤ 2^8 * (threeEighthsCutoff (i+1))^3 := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hupp) 3)
        _ ≤ (threeEighthsPopulation i)^8 := threeEighths_endpoint i hi50
        _ ≤ (raw i).card^8 := Nat.pow_le_pow_left (hpopulation i histart) 8)
  have hbigO := cubic_eighths_to_bigO (deletedUnion raw) N₀ hresult.2
  exact ⟨Erdos39AgentA.infinite_of_positive_power_isBigO _ (by norm_num) hbigO,
    hresult.1, hresult.2⟩

/-- Existential form of the explicit deleted-union theorem. -/
theorem deletion_threeEighths
    (raw : ℕ → Finset ℕ) (start : ℕ)
    (hsid : ∀ i, IsSidon (raw i : Set ℕ))
    (hcat : StageCategories raw)
    (hbound : ∀ i x, x ∈ raw i → 1 ≤ x ∧ x ≤ threeEighthsCutoff i)
    (hpopulation : ∀ i ≥ start, threeEighthsPopulation i ≤ (raw i).card)
    (hcollision : ∀ i ≥ start,
      2 * (AgentP.conflictPairs raw i).card ≤ (raw i).card) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ N ≥ threeEighthsCutoff (max start 50),
        N^3 ≤ (Set.Icc 1 N ∩ A).ncard^8 :=
  ⟨deletedUnion raw, deletedUnion_threeEighths raw start hsid hcat hbound hpopulation hcollision⟩

#print axioms deletedStage_card_le_count
#print axioms half_raw_le_twice_survivors
#print axioms deletion_all_scale_power
#print axioms exists_completed_stage
#print axioms threeEighths_endpoint
#print axioms deletedUnion_threeEighths
#print axioms deletion_threeEighths
#print axioms cubic_eighths_to_bigO

end AgentAK
