import Submission.Graph

/-! # Split and merge inequalities for a finite graph partition

For any prescribed density `a`, maximize the total weight of the parts, where the
weight of `A` is its internal incidence count minus `a * A.card ^ 2`. A sparse internal
cut would improve the partition by a split, and a dense pair of parts would improve
it by a merge. Both comparisons use the same exact weight identity.
-/

namespace EG.ClusterAux

open Finset

/-- The incidence count is symmetric, since the edges are unordered pairs. -/
theorem ec_comm (E : Edges) (X Y : Vert) : ec E X Y = ec E Y X := by
  simp only [ec, nb, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Sym2.eq_swap (a := x) (b := y)]

private theorem ec_union_left (E : Edges) {A B : Vert} (hd : Disjoint A B) (T : Vert) :
    ec E (A ∪ B) T = ec E A T + ec E B T := Finset.sum_union hd

private theorem ec_union_right (E : Edges) {A B : Vert} (hd : Disjoint A B) (T : Vert) :
    ec E T (A ∪ B) = ec E T A + ec E T B := by
  rw [ec_comm E T (A ∪ B), ec_union_left E hd, ec_comm E A T, ec_comm E B T]

/-- Partition the second argument of the incidence count. -/
theorem sum_ec_parts (E : Edges) {S : Vert} (P : Finpartition S) (A : Vert) :
    ∑ B ∈ P.parts, ec E A B = ec E A S := by
  calc
    _ = ∑ B ∈ P.parts, ec E B A := Finset.sum_congr rfl fun B _ => ec_comm E A B
    _ = ec E (P.parts.biUnion id) A := (Finset.sum_biUnion P.disjoint).symm
    _ = ec E A S := by rw [P.biUnion_parts, ec_comm]

private noncomputable def weight (E : Edges) (a : ℝ) (A : Vert) : ℝ :=
  (ec E A A : ℝ) - a * (A.card : ℝ) ^ 2

private theorem weight_union (E : Edges) (a : ℝ) {A B : Vert} (hd : Disjoint A B) :
    weight E a (A ∪ B) = weight E a A + weight E a B +
      2 * ((ec E A B : ℝ) - a * A.card * B.card) := by
  simp only [weight, ec_union_left E hd, ec_union_right E hd, ec_comm E B A,
    Finset.card_union_of_disjoint hd, Nat.cast_add]
  ring

/-- Optimality also holds locally: replace any subfamily `D` by a partition `T` of
exactly the same vertices, leaving all other parts alone. -/
private theorem exchange {S : Vert} {P : Finpartition S} {f : Vert → ℝ}
    (hmax : ∀ Q : Finpartition S, ∑ A ∈ Q.parts, f A ≤ ∑ A ∈ P.parts, f A)
    {D T : Finset Vert} (hD : D ⊆ P.parts) (hT : (T : Set Vert).PairwiseDisjoint id)
    (hne : ∅ ∉ T) (hcover : T.biUnion id = D.biUnion id) :
    ∑ A ∈ T, f A ≤ ∑ A ∈ D, f A := by
  classical
  let R := P.parts \ D
  have hun : R ∪ D = P.parts := Finset.sdiff_union_of_subset hD
  have hRD : Disjoint R D := disjoint_sdiff_self_left
  have hrsub : R ⊆ P.parts := Finset.sdiff_subset
  have hsep : Disjoint (R.biUnion id) (T.biUnion id) := by
    rw [hcover, Finset.disjoint_biUnion_left]
    intro A hA
    rw [Finset.disjoint_biUnion_right]
    intro B hB
    exact P.disjoint (hrsub hA) (hD hB) (fun h => (Finset.mem_sdiff.mp hA).2 (h ▸ hB))
  have hcross {A B : Vert} (hA : A ∈ R) (hB : B ∈ T) : Disjoint A B :=
    hsep.mono (Finset.subset_biUnion_of_mem id hA) (Finset.subset_biUnion_of_mem id hB)
  have hRT : Disjoint R T := Finset.disjoint_left.mpr fun _ hA hB =>
    P.ne_bot (hrsub hA) (disjoint_self.mp (hcross hA hB))
  let Q : Finpartition S := {
    parts := R ∪ T
    supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr (by
      rw [Finset.coe_union]
      exact (P.disjoint.subset hrsub).union hT fun _ hA _ hB _ => hcross hA hB)
    sup_parts := by
      rw [Finset.sup_eq_biUnion, Finset.union_biUnion, hcover, ← Finset.union_biUnion, hun,
        P.biUnion_parts]
    bot_notMem := fun h => (Finset.mem_union.mp h).elim (fun hr => P.bot_notMem (hrsub hr)) hne }
  have h := hmax Q
  change (∑ A ∈ R ∪ T, f A) ≤ ∑ A ∈ P.parts, f A at h
  rwa [← hun, Finset.sum_union hRT, Finset.sum_union hRD, add_le_add_iff_left] at h

/-- Simultaneous split stability and merge stability at the prescribed density `a`. -/
theorem exists_stable (E : Edges) (S : Vert) (a : ℝ) :
    ∃ P : Finpartition S, (∀ A ∈ P.parts, CutDense E A a) ∧
      ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B → (ec E A B : ℝ) ≤ a * A.card * B.card := by
  classical
  obtain ⟨P, hm⟩ := Finite.exists_max (fun P : Finpartition S => ∑ A ∈ P.parts, weight E a A)
  refine ⟨P, ?_, ?_⟩
  · intro A hA X hX
    by_cases hx : X = ∅
    · simp [hx]
    by_cases hy : A \ X = ∅
    · simp [hy]
    have hd : Disjoint X (A \ X) := Finset.disjoint_sdiff
    have hxy : X ≠ A \ X := fun h => hx (disjoint_self.mp ((congrArg (Disjoint X) h).mpr hd))
    have hu : X ∪ (A \ X) = A := Finset.union_sdiff_of_subset hX
    have h := exchange hm (D := {A}) (T := {X, A \ X}) (by simpa using hA)
      (by simp [Set.pairwiseDisjoint_insert, hd]) (by simp [Ne.symm hx, Ne.symm hy])
      (by simp [hu])
    have hs : weight E a X + weight E a (A \ X) ≤ weight E a A := by simpa [hxy] using h
    have hw := weight_union E a hd
    rw [hu] at hw
    linarith
  · intro A hA B hB hAB
    have hd := P.disjoint hA hB hAB
    have hu : A ∪ B ≠ ∅ := ((P.nonempty_of_mem_parts hA).mono (Finset.subset_union_left)).ne_empty
    have h := exchange hm (D := {A, B}) (T := {A ∪ B})
      (Finset.insert_subset_iff.mpr ⟨hA, Finset.singleton_subset_iff.mpr hB⟩)
      (by simp) (by simp [Ne.symm hu]) (by simp)
    have hs : weight E a (A ∪ B) ≤ weight E a A + weight E a B := by simpa [hAB] using h
    have hw := weight_union E a (show Disjoint A B from hd)
    linarith

end EG.ClusterAux
