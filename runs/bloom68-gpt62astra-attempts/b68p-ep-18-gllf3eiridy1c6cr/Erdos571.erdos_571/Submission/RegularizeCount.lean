import Mathlib

/-! Ordered edge counts on vertex subsets, and minimum-degree pruning. -/

namespace E571.RegularizeTools
open SimpleGraph Finset
open scoped Classical

variable {V : Type} (G : SimpleGraph V)

/-- Number of neighbors of `x` in `T`. -/
noncomputable def degOn (T : Finset V) (x : V) : ℕ := (T.filter (G.Adj x)).card

/-- Number of ordered adjacent pairs in `S × T` (no disjointness is required). -/
noncomputable def mass (S T : Finset V) : ℕ := ∑ x ∈ S, degOn G T x

theorem mass_swap (S T : Finset V) : mass G S T = mass G T S := by
  calc
    _ = ∑ y ∈ T, (S.filter fun x => G.Adj x y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = _ := by
      unfold mass degOn
      apply sum_congr rfl
      intro y _
      congr 1
      exact filter_congr fun x _ => G.adj_comm _ _

theorem degOn_mono {A B : Finset V} (h : A ⊆ B) (x : V) : degOn G A x ≤ degOn G B x :=
  card_le_card (filter_subset_filter _ h)

theorem mass_mono {A B S T : Finset V} (hA : A ⊆ S) (hB : B ⊆ T) :
    mass G A B ≤ mass G S T := by
  exact (sum_le_sum fun x _ => degOn_mono G hB x).trans (sum_le_sum_of_subset hA)

/-- Deleting `B` costs at most twice its incident mass (one charge per orientation). -/
theorem mass_remove {B S : Finset V} (hB : B ⊆ S) :
    mass G S S ≤ mass G (S \ B) (S \ B) + 2 * mass G B S := by
  have split (T : Finset V) : mass G (S \ B) T + mass G B T = mass G S T := sum_sdiff hB
  have h₁ := split S
  have h₂ := split (S \ B)
  rw [mass_swap G (S \ B) S] at h₁
  have h₃ : mass G B (S \ B) ≤ mass G B S := mass_mono G Subset.rfl sdiff_subset
  omega

/-- Markov's bound for vertices whose degree exceeds `q` times the mean. -/
theorem high_card (S : Finset V) (q : ℕ) (he : 0 < mass G S S) :
    (S.filter (fun x => q * mass G S S < S.card * degOn G S x)).card * q ≤ S.card := by
  let B := S.filter (fun x => q * mass G S S < S.card * degOn G S x)
  apply Nat.le_of_mul_le_mul_right (c := mass G S S) _ he
  calc
    B.card * q * mass G S S = ∑ _x ∈ B, q * mass G S S := by simp [mul_assoc]
    _ ≤ ∑ x ∈ B, S.card * degOn G S x := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ = S.card * mass G B S := (mul_sum ..).symm
    _ ≤ S.card * mass G S S := Nat.mul_le_mul_left _ (mass_mono G (filter_subset ..) Subset.rfl)

/-- Sum the incidences of `B` over a partition of the other endpoint. -/
theorem mass_partition (B S : Finset V) (P : Finpartition S) :
    mass G B S = ∑ T ∈ P.parts, mass G T B := by
  rw [mass_swap G B S]
  unfold mass
  conv_lhs => rw [← P.biUnion_parts]
  exact sum_biUnion P.supIndep.pairwiseDisjoint

/-- Peel low-degree vertices by maximizing the excess of the ordered edge count
above `2*t` times the order. Strictly positive initial excess keeps the remainder nonempty. -/
theorem nonempty_core (L : Finset V) (t : ℝ)
    (h : 2 * t * L.card < (mass G L L : ℝ)) :
    ∃ U ⊆ L, U.Nonempty ∧ ∀ x ∈ U, t ≤ (degOn G U x : ℝ) := by
  let excess (U : Finset V) : ℝ := mass G U U - 2 * t * U.card
  obtain ⟨U, hU, hmax⟩ := exists_max_image L.powerset excess ⟨L, mem_powerset_self L⟩
  have hUL := mem_powerset.mp hU
  have hpos : 0 < excess U := (sub_pos.mpr h).trans_le (hmax _ (mem_powerset_self L))
  refine ⟨U, hUL, ?_, ?_⟩
  · by_contra! h0
    simp [h0, excess, mass] at hpos
  · intro x hx
    have hdel := mass_remove G (singleton_subset_iff.mpr hx)
    have he : (mass G U U : ℝ) ≤ mass G (U.erase x) (U.erase x) + 2 * (degOn G U x : ℝ) := by
      exact_mod_cast (by simpa [sdiff_singleton_eq_erase, mass] using hdel :
        mass G U U ≤ mass G (U.erase x) (U.erase x) + 2 * degOn G U x)
    have hopt := hmax (U.erase x) (mem_powerset.mpr ((erase_subset ..).trans hUL))
    change (mass G (U.erase x) (U.erase x) : ℝ) - 2 * t * (U.erase x).card ≤
      mass G U U - 2 * t * U.card at hopt
    have hc : ((U.erase x).card : ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hx
    rw [← hc] at hopt
    linarith

/-- Convert the restricted degree to the degree in the actual induced graph. -/
theorem degree_on_induce [Fintype V] (U : Finset V) (x : U) :
    (G.induce (U : Set V)).degree x = degOn G U x := by
  have he := congrArg Finset.card (G.map_neighborFinset_induce (s := (U : Set V)) x)
  rw [card_map, card_neighborFinset_eq_degree, Finset.toFinset_coe] at he
  calc
    _ = (G.neighborFinset x.val ∩ U).card := by convert! he
    _ = _ := by
      unfold degOn
      congr 1
      ext v
      simp [and_comm]

theorem mass_univ [Fintype V] [DecidableRel G.Adj] :
    mass G univ univ = 2 * G.edgeFinset.card := by
  convert G.sum_degrees_eq_twice_card_edges using 1
  unfold mass
  apply sum_congr rfl
  intro x _
  simp only [degree, neighborFinset_eq_filter, degOn]
  congr 1
  ext v
  simp

end E571.RegularizeTools
