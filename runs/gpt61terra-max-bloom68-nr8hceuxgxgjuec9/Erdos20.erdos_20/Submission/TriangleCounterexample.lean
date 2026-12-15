import Submission.FiniteSunflower

/-!
# Two triangles: a sharp lower bound for the 2-uniform case

The six edges of two vertex-disjoint triangles form a 2-uniform family
without a 3-sunflower.  In particular, `7 ≤ Erdos20.f 2 3`.
This is a finite counterexample to threshold 6, not to the general conjecture.
-/

namespace Erdos20TriangleCounterexample

open Set

/-- The six edges of two vertex-disjoint triangles. -/
def edge (i : Fin 2 × Fin 3) : Finset (Fin 2 × Fin 3) := {i, (i.1, i.2 + 1)}

/-- The edges as a family of sets on six vertices. -/
def family : Set (Set (Fin 2 × Fin 3)) :=
  Set.range (fun i : Fin 2 × Fin 3 => ((edge i) : Set (Fin 2 × Fin 3)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem edge_injective : Function.Injective edge := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem edge_size : ∀ i, (edge i).card = 2 := by
  decide

/- Kernel-checked finite enumeration rules out equal pairwise intersections. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bad_triples : ∀ i j l : Fin 2 × Fin 3, i ≠ j → i ≠ l → j ≠ l →
    edge i ∩ edge j ≠ edge i ∩ edge l ∨
      edge i ∩ edge j ≠ edge j ∩ edge l := by
  decide

theorem family_card : family.ncard = 6 := by
  have hinj : Function.Injective (fun i : Fin 2 × Fin 3 => ((edge i) : Set (Fin 2 × Fin 3))) :=
    Finset.coe_injective.comp edge_injective
  simpa [family] using Set.ncard_range_of_injective hinj

theorem family_uniform : ∀ A ∈ family, A.ncard = 2 := by
  rintro A ⟨i, rfl⟩
  simpa only [Set.ncard_coe_finset] using edge_size i

theorem no_three_sunflower {S : Set (Set (Fin 2 × Fin 3))}
    (hSsub : S ⊆ family) (hcard : S.ncard = 3) : ¬ IsSunflower S := by
  intro hsun
  have hSfinite : S.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC⟩ :=
    (Set.two_lt_ncard_iff hSfinite).mp (by omega)
  rcases hSsub hA with ⟨i, rfl⟩
  rcases hSsub hB with ⟨j, rfl⟩
  rcases hSsub hC with ⟨l, rfl⟩
  have hij : i ≠ j := fun h => hAB (congrArg (fun i => ((edge i) : Set (Fin 2 × Fin 3))) h)
  have hil : i ≠ l := fun h => hAC (congrArg (fun i => ((edge i) : Set (Fin 2 × Fin 3))) h)
  have hjl : j ≠ l := fun h => hBC (congrArg (fun i => ((edge i) : Set (Fin 2 × Fin 3))) h)
  obtain ⟨K, hK⟩ := hsun
  have h1 : edge i ∩ edge j = edge i ∩ edge l := by
    apply Finset.coe_injective
    simpa only [Finset.coe_inter] using (hK hA hB hAB).trans (hK hA hC hAC).symm
  have h2 : edge i ∩ edge j = edge j ∩ edge l := by
    apply Finset.coe_injective
    simpa only [Finset.coe_inter] using (hK hA hB hAB).trans (hK hB hC hBC).symm
  rcases bad_triples i j l hij hil hjl with hbad | hbad
  · exact hbad h1
  · exact hbad h2

/-- Six distinct 2-sets with no 3-sunflower: the sharp lower-bound example. -/
theorem six_edge_counterexample :
    family.ncard = 6 ∧ (∀ A ∈ family, A.ncard = 2) ∧
      (∀ S : Set (Set (Fin 2 × Fin 3)),
        S ⊆ family → S.ncard = 3 → ¬ IsSunflower S) := by
  exact ⟨family_card, family_uniform, fun _ hS hcard => no_three_sunflower hS hcard⟩

/-- Threshold 6 fails, so the attained threshold at rank two is at least 7. -/
theorem f_two_three_ge_seven : 7 ≤ Erdos20.f 2 3 := by
  have ht : Erdos20Analysis.Threshold 2 3 (Erdos20.f 2 3) :=
    Erdos20FiniteLemma.f_is_threshold 2 3 (by decide)
  by_contra h
  have hle : Erdos20.f 2 3 ≤ family.ncard := by rw [family_card]; omega
  obtain ⟨S, hSsub, hScard, hSsun⟩ := ht family ⟨family_uniform, hle⟩
  exact no_three_sunflower hSsub hScard hSsun


end Erdos20TriangleCounterexample
