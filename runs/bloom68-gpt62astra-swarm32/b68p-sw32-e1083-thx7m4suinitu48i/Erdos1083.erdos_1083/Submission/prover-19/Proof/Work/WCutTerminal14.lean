import Submission.Proof.Work.WCutGate14
import Submission.Proof.Work.DictFinite

/-!
# Fixed-witness edge counting at rank zero

`Work.DictFinite` already proves the dictionary-to-grid theorem. Here we apply
it also when only one *vanishing relation*, not a membership dictionary, is
supplied per coordinate. The dictionary is valid on the larger product of zero
sets, not necessarily on the original support. An arbitrary finite edge sample
in the resulting cover is priced by its largest actual fixed-witness fiber.
-/

namespace Erdos1083.WitnessCut14.Terminal

open Finset MvPolynomial

noncomputable section

variable {σ ι τ K : Type*} [Field K] [Algebra K ℝ]

/-- One common equation on each coordinate, not a separate equation per point.
Use `J i = Fin 1` or the subtype of `{i}`. Consumers require each `J i` to be unique. -/
def OneSlotRelations (K : Type*) [Field K] [Algebra K ℝ] (S : Set (σ → ℝ))
    (J : σ → Type*) (D : ℕ) : Prop :=
  ∀ i, ∃ p : MvPolynomial (J i) K, p ≠ 0 ∧ p.totalDegree ≤ D ∧
    ∀ v ∈ S, aeval (fun _ : J i ↦ v i) p = 0

/-- Feed a projection-relation oracle (in particular `allCoordinateRelations` of f401)
into the one-slot API: at rank zero every singleton has empty projection interior. -/
theorem relations_of_rank_zero [Fintype σ] {S : Set (σ → ℝ)} {D : ℕ}
    (h0 : (RealRank.active S).sup Finset.card = 0)
    (hrel : ∀ I : Finset σ, interior (RealRank.project ((↑) : I → σ) S) = ∅ →
      ∃ p : MvPolynomial I K, p ≠ 0 ∧ p.totalDegree ≤ D ∧
        ∀ u ∈ RealRank.project ((↑) : I → σ) S, eval₂ (algebraMap K ℝ) u p = 0) :
    OneSlotRelations K S (fun i ↦ ({i} : Finset σ)) D := by
  intro i
  have hi : {i} ∉ RealRank.active S := by
    intro h
    have hl := Finset.le_sup (f := Finset.card) h
    simp [h0] at hl
  obtain ⟨p, hp, hd, hz⟩ := hrel {i} (Set.not_nonempty_iff_eq_empty.mp (RealRank.mem_active.not.mp hi))
  refine ⟨p, hp, hd, fun v hv ↦ hz _ ⟨v, hv, ?_⟩⟩
  funext j
  exact congrArg v (mem_singleton.mp j.property)

/-- Global finite witness cover from the relations alone. Apply the existing
`finset_cover_of_inactive_singletons` to the product of their one-slot zero loci.
In particular the bound holds for empty supports, `D = 0`, and empty `σ`. -/
theorem cover_of_relations [Fintype σ] {S : Set (σ → ℝ)} {J : σ → Type*}
    [∀ i, Unique (J i)] {D : ℕ} (hr : OneSlotRelations K S J D) :
    ∃ T : Finset (σ → ℝ), S ⊆ ↑T ∧ T.card ≤ D ^ Fintype.card σ := by
  classical
  choose p hp hd hz using hr
  let Z : Set (σ → ℝ) := {v | ∀ i, aeval (fun _ : J i ↦ v i) (p i) = 0}
  have hSZ : S ⊆ Z := fun v hv i ↦ hz i v hv
  have zero (i : σ) (u : J i → ℝ) (hu : u ∈ RealRank.project (fun _ : J i ↦ i) Z) :
      aeval u (p i) = 0 := by
    obtain ⟨v, hv, rfl⟩ := hu
    exact hv i
  have hdict (i : σ) : RealRank.BoundedDict K (RealRank.project (fun _ : J i ↦ i) Z) 1 D := by
    refine ⟨{p i}, ?_, by simp, by simpa using hd i⟩
    intro u hu u' hmatch
    have hs := hmatch (p i) (mem_singleton_self _)
    rw [zero i u hu, sign_zero] at hs
    obtain ⟨v, hv, _⟩ := hu
    let v' := Function.update v i (u' default)
    have hui : (fun _ : J i ↦ v' i) = u' := by
      funext j
      exact (Function.update_self ..).trans (congrArg u' (Subsingleton.elim _ _))
    refine ⟨v', ?_, hui⟩
    intro j
    by_cases hj : j = i
    · subst j
      rw [hui]
      exact sign_eq_zero_iff.mp hs.symm
    · simpa only [v', Function.update_of_ne hj] using hv j
  have hinactive (i : σ) : {i} ∉ RealRank.active Z := by
    rw [RealRank.singleton_mem_active_iff]
    intro h
    have hi := (RealRank.interior_project_unique_iff (fun _ : J i ↦ i) Z).mpr h
    let := Fintype.ofFinite (J i)
    obtain ⟨u, hu, hn⟩ := (RealRank.dense_test (p i) (hp i)).inter_open_nonempty _ isOpen_interior hi
    exact hn (zero i u (interior_subset hu))
  obtain ⟨T, hZT, hT⟩ := RealRank.finset_cover_of_inactive_singletons hdict hinactive
  exact ⟨T, hSZ.trans hZT, by simpa only [one_mul] using hT⟩

/-- The cardinality bound is for the whole support, not only sampled witnesses. -/
theorem finite_ncard_of_relations [Fintype σ] {S : Set (σ → ℝ)} {J : σ → Type*}
    [∀ i, Unique (J i)] {D : ℕ} (hr : OneSlotRelations K S J D) :
    S.Finite ∧ S.ncard ≤ D ^ Fintype.card σ := by
  obtain ⟨T, hST, hT⟩ := cover_of_relations hr
  exact ⟨T.finite_toSet.subset hST, (Set.ncard_le_ncard hST T.finite_toSet).trans
    ((Set.ncard_coe_finset T).le.trans hT)⟩

open Classical in
/-- Maximum number of selected edges assigned to one actual witness (zero for no edges). -/
def maxFiber [DecidableEq τ] (E : Finset ι) (w : ι → τ) : ℕ :=
  (E.image w).sup (fun v ↦ (E.filter fun e ↦ w e = v).card)

open Classical in
theorem maxFiber_le [DecidableEq τ] {E : Finset ι} {w : ι → τ} {M : ℕ}
    (h : ∀ v ∈ E.image w, (E.filter fun e ↦ w e = v).card ≤ M) : maxFiber E w ≤ M :=
  Finset.sup_le h

open Classical in
/-- This counting step can also consume an existing dictionary-based cover directly. -/
theorem counts_of_cover [DecidableEq τ] {E : Finset ι} {w : ι → τ} {S : Set τ} {B : ℕ}
    (hc : ∃ T : Finset τ, S ⊆ ↑T ∧ T.card ≤ B) (hw : ∀ e ∈ E, w e ∈ S) :
    (E.image w).card ≤ B ∧ E.card ≤ B * maxFiber E w := by
  obtain ⟨T, hST, hT⟩ := hc
  have himg : E.image w ⊆ T := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    exact hST (hw e he)
  have hB := (card_le_card himg).trans hT
  refine ⟨hB, ?_⟩
  calc E.card ≤ maxFiber E w * (E.image w).card :=
         Finset.card_le_mul_card_image E _ (fun v hv ↦ Finset.le_sup (f := fun u ↦ (E.filter fun e ↦ w e = u).card) hv)
       _ ≤ maxFiber E w * B := Nat.mul_le_mul_left _ hB
       _ = _ := Nat.mul_comm ..

open Classical in
/-- Direct terminal for finite edges, with no bound on collisions of witness vectors. -/
theorem counts_of_relations [Fintype σ] {S : Set (σ → ℝ)} {J : σ → Type*}
    [∀ i, Unique (J i)] {D : ℕ} {E : Finset ι} {w : ι → σ → ℝ}
    (hr : OneSlotRelations K S J D) (hw : ∀ e ∈ E, w e ∈ S) :
    (E.image w).card ≤ D ^ Fintype.card σ ∧ E.card ≤ D ^ Fintype.card σ * maxFiber E w :=
  counts_of_cover (cover_of_relations hr) hw

end
end Erdos1083.WitnessCut14.Terminal
