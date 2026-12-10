import Submission.GroupDefs

/-! # Size and terminal avoidance of the forbidden set -/

namespace EG184.GroupRoute

universe u v w

variable {V : Type u} {I : Type v} {J : Type w} [DecidableEq V]
  {G : SimpleGraph V} {a b : I → V} {g : I → J} {s : Finset I}
  {p : ∀ j, G.Walk (a j) (b j)} {L h q : ℕ}

private theorem support_card_le (K : Packed G a b g s p L h) {j : I} (hj : j ∈ s) :
    (p j).support.toFinset.card ≤ L + 1 := by
  calc
    _ ≤ (p j).support.length := List.toFinset_card_le _
    _ = (p j).length + 1 := (p j).length_support
    _ ≤ L + 1 := Nat.add_le_add_right (K.len j hj) 1

variable [Fintype V]

/-- Count internal incidences by request rather than by vertex. -/
private theorem sum_inside_le (K : Packed G a b g s p L h) :
    ∑ z, inside G a b s p z ≤ s.card * (L + 1) := by
  classical
  calc
    ∑ z, inside G a b s p z = ∑ j ∈ s,
        (Finset.univ.filter (fun z => z ∈ (p j).support ∧ z ≠ a j ∧ z ≠ b j)).card := by
      simp only [inside, Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ s.card * (L + 1) := by
      apply Finset.sum_le_card_nsmul
      intro j hj
      refine (Finset.card_le_card ?_).trans (support_card_le K hj)
      exact fun z hz => List.mem_toFinset.mpr (Finset.mem_filter.mp hz).2.1

variable [Fintype I]

open scoped Classical in
/-- Saturated vertices are charged to internal incidences, and both remaining
parts of the forbidden set are charged only to requests of the same cohort. -/
theorem Packed.forbidden_card (K : Packed G a b g s p L h) (i : I) (hpos : 0 < h)
    (hgroup : ∀ i : I, (Finset.univ.filter (fun j => g j = g i)).card ≤ q) :
    (forbidden G a b g s p h i).card ≤ Fintype.card I * (L + 1) / h + q * (L + 3) := by
  classical
  let sat := (Finset.univ.filter (fun z => h ≤ inside G a b s p z)) \ {a i, b i}
  have hsat : sat.card ≤ Fintype.card I * (L + 1) / h := by
    apply (Nat.le_div_iff_mul_le hpos).2
    calc
      sat.card * h ≤ ∑ z ∈ sat, inside G a b s p z :=
        sat.card_nsmul_le_sum _ _ fun _ hz => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
      _ ≤ ∑ z, inside G a b s p z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ s.card * (L + 1) := sum_inside_le K
      _ ≤ Fintype.card I * (L + 1) := Nat.mul_le_mul_right _ (Finset.card_le_univ s)
  have le_group (t : Finset I) (ht : ∀ j ∈ t, g j = g i) : t.card ≤ q := by
    refine (Finset.card_le_card ?_).trans (hgroup i)
    exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht j hj⟩
  let old := s.filter (fun j => g j = g i)
  let paths := old.biUnion (fun j => (p j).support.toFinset)
  have hpaths : paths.card ≤ q * (L + 1) := calc
    paths.card ≤ old.card * (L + 1) := Finset.card_biUnion_le_card_mul old _ _ fun j hj =>
      support_card_le K (Finset.mem_filter.mp hj).1
    _ ≤ _ := Nat.mul_le_mul_right _ (le_group old fun _ hj => (Finset.mem_filter.mp hj).2)
  let other := Finset.univ.filter (fun j => j ≠ i ∧ g j = g i)
  let ends := other.biUnion (fun j => ({a j, b j} : Finset V))
  have hends : ends.card ≤ q * 2 := calc
    ends.card ≤ other.card * 2 := Finset.card_biUnion_le_card_mul other _ _ fun _ _ =>
      Finset.card_le_two
    _ ≤ _ := Nat.mul_le_mul_right _ (le_group other fun _ hj => (Finset.mem_filter.mp hj).2.2)
  calc
    (forbidden G a b g s p h i).card ≤ (sat ∪ paths).card + ends.card :=
      Finset.card_union_le _ _
    _ ≤ sat.card + paths.card + ends.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ Fintype.card I * (L + 1) / h + q * (L + 1) + q * 2 :=
      Nat.add_le_add (Nat.add_le_add hsat hpaths) hends
    _ = _ := by ring

/-- Neither terminal of a fresh request is forbidden. -/
theorem Packed.terminals_free (K : Packed G a b g s p L h) {i : I} (hi : i ∉ s)
    (sep : ∀ i j, i ≠ j → g i = g j →
      Disjoint ({a i, b i} : Finset V) ({a j, b j} : Finset V)) :
    a i ∉ forbidden G a b g s p h i ∧ b i ∉ forbidden G a b g s p h i := by
  classical
  have free {z : V} (hz : z ∈ ({a i, b i} : Finset V)) : z ∉ forbidden G a b g s p h i := by
    intro hf
    simp only [forbidden, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hf
    rcases hf with ((hsat | ⟨j, ⟨hj, hg⟩, hzj⟩) | ⟨j, ⟨hji, hg⟩, hzj⟩)
    · exact hsat.2 hz
    · obtain ⟨ha, hb⟩ := K.safe j hj i (fun e => hi (e ▸ hj)) hg
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha hzj
      · exact hb ((Finset.mem_singleton.mp hz) ▸ hzj)
    · exact Finset.disjoint_left.mp (sep j i hji hg) hzj hz
  exact ⟨free (by simp), free (by simp)⟩

end EG184.GroupRoute
