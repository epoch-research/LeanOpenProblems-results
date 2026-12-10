import Submission.ReservoirMarking

/-!
# Selecting from different physical reservoirs

The reservoirs at different ports may overlap arbitrarily. Each is a physical
packing on its own; the finite forbidden-set lemma then selects one child per
port, avoiding all old vertices and every earlier selected nonroot. The budget
is `|old| + t * |child nonroots|`, so it is no larger than the order of the
completed graft power. Nonempty child interiors are explicit.
-/

noncomputable section
open scoped Classical

namespace Erdos571.Reservoir

open Finset SimpleGraph RootedPacking

variable {R A V : Type*} [Fintype A] [Nonempty A]
  {H : SimpleGraph (R ⊕ A)} {G : SimpleGraph V}

/-- Greedy selection from unrelated physical root fibres. All pairs of
nonroot roles are compared, and the entire old forbidden set is avoided. -/
theorem select_reservoirs {t Q : ℕ} (w : Fin t → R → V)
    (hamp : ∀ i, Ample H G (w i) Q) (S : Finset V)
    (hbudget : S.card + t * Fintype.card A ≤ Q) :
    ∃ c : Fin t → Copy H G, (∀ i, HasRoots (c i) (w i)) ∧
      InternallyDisjoint c ∧ ∀ i, Disjoint (nonrootImage (c i)) (S : Set V) := by
  induction t generalizing S with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    have hapos : 0 < Fintype.card A := Fintype.card_pos
    have hsmall : S.card < Q := by
      have : 0 < (t + 1) * Fintype.card A := Nat.mul_pos (by omega) hapos
      omega
    obtain ⟨c₀, hc₀, hd₀⟩ := (hamp 0).exists_copy_avoiding S hsmall
    let S' := S ∪ nonrootFinset c₀
    have hcard : S'.card ≤ S.card + Fintype.card A := by
      simpa [S'] using Finset.card_union_le S (nonrootFinset c₀)
    have hbudget' : S'.card + t * Fintype.card A ≤ Q := by
      rw [Nat.add_mul, Nat.one_mul] at hbudget
      omega
    obtain ⟨c, hc, hd, havoid⟩ := ih (fun i => w i.succ)
      (fun i => hamp i.succ) S' hbudget'
    have hcross (i : Fin t) : Disjoint (nonrootImage (c i)) (nonrootImage c₀) := by
      apply (havoid i).mono_right
      intro v hv
      apply Finset.mem_union_right
      change v ∈ (nonrootFinset c₀ : Set V)
      rwa [coe_nonrootFinset]
    refine ⟨Fin.cons c₀ c, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hc₀
      · exact hc j
    · apply (internallyDisjoint_iff _).mpr
      intro i j hij a b hab
      revert hij hab
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro h
          exact (h rfl).elim
        · intro _ he
          exact Set.disjoint_left.mp (hcross j').symm ⟨a, rfl⟩ ⟨b, he.symm⟩
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _ he
          exact Set.disjoint_left.mp (hcross i') ⟨a, rfl⟩ ⟨b, he.symm⟩
        · intro h he
          exact (internallyDisjoint_iff c).mp hd i' j'
            (fun h' => h (congrArg Fin.succ h')) a b he
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hd₀
      · exact (havoid j).mono_right (by
          intro v hv
          exact Finset.mem_union_left _ hv)

omit [Fintype A] [Nonempty A] in
/-- A root/nonroot-preserving projection keeps physical disjointness. Unused
vertices and roots are discarded; they do not enter the later target budget. -/
theorem ample_project {R' A' : Type*} {H' : SimpleGraph (R' ⊕ A')}
    {w : R → V} {w' : R' → V} {Q : ℕ}
    (p : Copy H' H) (root : R' → R) (interior : A' → A)
    (hroot : ∀ r, p (.inl r) = .inl (root r))
    (hinterior : ∀ a, p (.inr a) = .inr (interior a))
    (hw : ∀ r, w (root r) = w' r) (hamp : Ample H G w Q) :
    Ample H' G w' Q := by
  obtain ⟨c, hc, hd⟩ := hamp
  refine ⟨fun i => (c i).comp p, ?_, ?_⟩
  · intro i r
    simp only [Copy.comp_apply, hroot]
    exact (hc i (root r)).trans (hw r)
  · apply (internallyDisjoint_iff _).mpr
    intro i j hij a b he
    apply (internallyDisjoint_iff c).mp hd i j hij (interior a) (interior b)
    simpa only [Copy.comp_apply, hinterior] using he

end Erdos571.Reservoir
