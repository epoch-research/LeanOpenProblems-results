import Submission.Proof66.Work66.Calibrated
import Submission.Proof66.Work66.ResiduePartition

/-! Instantiate the calibrated prefix query with a pair of age layouts. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout
open Radix

def query (L : Layout) (i j n J : ℕ) (E : Finset (Fin J)) : WordQuery where
  base := min (L.bot i) (L.bot j)
  depth := max i j - min (L.bot i) (L.bot j)
  J := J
  t := n
  keep := E
  leftOn := fun s ↦ s ∈ L.active i
  rightOn := fun s ↦ s ∈ L.active j
  leftLabel := fun j' ↦ j'.val % L.J i
  rightLabel := fun j' ↦ ((n+J-j'.val)%J) % L.J j

@[simp] theorem query_end (L : Layout) (i j n J : ℕ) (E : Finset (Fin J)) :
    (L.query i j n J E).base + (L.query i j n J E).depth = max i j :=
  Nat.add_sub_of_le <| (min_le_left _ _).trans ((L.bot_le _).trans (le_max_left _ _))

/-- Filtered full-period count, with the specified subset of the common tag modulus. -/
def restrictedReps (L : Layout) (i j n J : ℕ) (hJ : 0 < J) (E : Finset (Fin J)) : ℕ := by
  classical
  let P := fun t s z ↦ (L.slot s).mask t z
  exact ((L.markedPairs i j n P P).filter (fun z ↦ (⟨z.1%J, Nat.mod_lt _ hJ⟩ : Fin J) ∈ E)).card

theorem query_total (L : Layout) (i j n J : ℕ) (hJ : 0 < J)
    (hi : L.J i ∣ J) (hj : L.J j ∣ J) (hMb : J ∣ L.M (min (L.bot i) (L.bot j))) (E : Finset (Fin J)) :
    (L.query i j n J E).total L = L.restrictedReps i j n J hJ E := by
  classical
  let P := fun t s z ↦ (L.slot s).mask t z
  have h := markedPairs_partition_keep L i j n J hJ hi hj hMb P P E
  simp only [periodicMate_add_sub] at h
  refine Eq.trans ?_ h.symm
  rw [WordQuery.total, ← sum_attach E]
  unfold WordQuery.pre
  simp only [query_end]
  rfl

private theorem activeP (L : Layout) {b i u : ℕ} (hb : b ≤ L.bot i) (hu : i ≤ u) :
    (∏ s ∈ Ico b u, if s ∈ L.active i then (L.slot s).p else 1) = L.P i := by
  rw [prod_ite_mem]
  have hh : L.active i ⊆ Ico b u := Ico_subset_Ico hb hu
  rw [inter_eq_right.mpr hh, P]

/-- The normalization multiplies the `p` factors of the two stages irrespective of the
minimum archive position. -/
theorem query_used_prod (L : Layout) (i j n J : ℕ) (E : Finset (Fin J)) :
    (∏ k : Fin (L.query i j n J E).depth, (L.query i j n J E).used L k) = L.P i * L.P j := by
  classical
  let b := min (L.bot i) (L.bot j)
  let u := max i j
  let p := fun (i s : ℕ) ↦ if s ∈ L.active i then (L.slot s).p else 1
  trans (∏ k : Fin (u-b), p i (b+k) * p j (b+k))
  · apply prod_congr rfl
    intro k _
    simp only [WordQuery.used, query]
    dsimp only [p,b]
    congr 1 <;> congr 1
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ p i (b+k) * p j (b+k)),
      ← prod_Ico_eq_prod_range (fun s ↦ p i s * p j s), prod_mul_distrib]
  exact congrArg₂ (· * ·) (activeP L (min_le_left _ _) (le_max_left _ _))
    (activeP L (min_le_right _ _) (le_max_right _ _))

theorem query_value (L : Layout) (i j n J : ℕ) (hJ : 0 < J)
    (hi : L.J i ∣ J) (hj : L.J j ∣ J) (hMb : J ∣ L.M (min (L.bot i) (L.bot j))) (E : Finset (Fin J)) :
    (L.query i j n J E).value L =
      (L.restrictedReps i j n J hJ E : ℝ) * L.P i * L.P j / L.M (max i j) := by
  rw [WordQuery.value, query_total L i j n J hJ hi hj hMb, query_end, ← Nat.cast_prod,
    query_used_prod, Nat.cast_mul, mul_assoc]

end E66.Layout
