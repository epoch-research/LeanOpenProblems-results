import Submission.Proof.Work.DualSCore10

/-! # Tests and weighted incidence sums for blue cuts -/

namespace Erdos1083.DualSimplex10

noncomputable section

open Finset

variable {D U : ℕ} {I : Type*} [Fintype I] {Y : Finset (Point D)} {L : I → Form D}



theorem vertex_zero_or_straddles {f : Form D} {v : Vertices D} {x : Point D}
    (hx : x ∈ hull v) (hz : f x = 0) : (∃ j, f (v j) = 0) ∨ Straddles f v := by
  by_cases h : ∃ j, f (v j) = 0
  · exact Or.inl h
  right
  have hnz (i) : f (v i) ≠ 0 := fun hi => h ⟨i, hi⟩
  constructor
  · by_contra! hn
    have hlt : hull v ⊆ f ⁻¹' Set.Iio 0 := convexHull_min
      (Set.range_subset_iff.mpr fun i => (hn i).lt_of_ne (hnz i))
      ((convex_Iio (𝕜 := ℝ) 0).affine_preimage f)
    exact (hlt hx : f x < 0).ne hz
  · by_contra! hp
    have hgt : hull v ⊆ f ⁻¹' Set.Ioi 0 := convexHull_min
      (Set.range_subset_iff.mpr fun i => (hp i).lt_of_ne (hnz i).symm)
      ((convex_Ioi (𝕜 := ℝ) 0).affine_preimage f)
    exact (hgt hx : 0 < f x).ne' hz

open Classical in


theorem conflicts_weighted {Q : Type*} [Fintype Q] (w : Q → ℕ) (F : Q → Form D)
    (v : Vertices D) : (conflicts (fun i : Σ q, Fin (w q) => F i.1) v).card =
      ∑ q, if Straddles (F q) v then w q else 0 := by
  classical
  rw [conflicts, Finset.card_filter, Fintype.sum_sigma]
  exact sum_congr rfl fun q _ => by by_cases h : Straddles (F q) v <;> simp [h]

namespace BlueCut



def tests (c : BlueCut Y L U) : Finset (Point D) :=
  univ.biUnion fun g => published (c.vertices g)

@[simp] theorem mem_tests (c : BlueCut Y L U) (x : Point D) :
    x ∈ c.tests ↔ ∃ g j, c.vertices g j = x := by classical simp [tests, published]

theorem card_tests_le (c : BlueCut Y L U) : c.tests.card ≤ c.M * (D+1) := by
  classical
  calc
    _ ≤ ∑ g : Fin c.M, (published (c.vertices g)).card := card_biUnion_le
    _ ≤ ∑ _ : Fin c.M, (D+1) := sum_le_sum fun g _ => card_published_le _
    _ = _ := by simp



theorem incidence_mem_conflicts (c : BlueCut Y L U) (i : I) (y : Y)
    (hstrict : ∀ p ∈ c.tests, L i p ≠ 0) (hy : L i y.val = 0) :
    i ∈ conflicts L (c.vertices (c.assign y)) := by
  apply (mem_conflicts ..).mpr
  apply (vertex_zero_or_straddles (c.contains y) hy).resolve_left
  rintro ⟨j,hj⟩
  exact hstrict _ ((c.mem_tests _).mpr ⟨_,j,rfl⟩) hj


def crossedGroups (c : BlueCut Y L U) (i : I) : Finset (Fin c.M) := by
  classical exact univ.filter fun g => i ∈ conflicts L (c.vertices g)


def crossedMass (c : BlueCut Y L U) (i : I) : ℕ :=
  ∑ g ∈ c.crossedGroups i, (c.group g).card

open Classical in
theorem crossedMass_eq (c : BlueCut Y L U) (i : I) : c.crossedMass i =
    (univ.filter fun y : Y => i ∈ conflicts L (c.vertices (c.assign y))).card := by
  classical
  simp only [crossedMass, group]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [crossedGroups, mem_filter, mem_univ, true_and]


theorem sum_crossedMass (c : BlueCut Y L U) : ∑ i, c.crossedMass i = c.badPairs.card := by
  classical
  rw [badPairs, Finset.card_filter, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun i _ => by rw [crossedMass_eq, Finset.card_filter]

theorem weighted_bound (c : BlueCut Y L U) : U * ∑ i, c.crossedMass i ≤ Y.card * Fintype.card I := by
  rw [sum_crossedMass]; exact c.double_count

















end BlueCut
end
end Erdos1083.DualSimplex10
