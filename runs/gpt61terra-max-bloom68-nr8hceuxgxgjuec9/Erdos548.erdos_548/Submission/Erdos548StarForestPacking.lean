import Submission.Erdos548StarForestSwapCore
import Submission.Erdos548CriticalCore

/-!
Star-forest packing by minimizing edges among the prospective centers.
This file does not assert the unrestricted Erdős--Sós conjecture.
-/

open Finset SimpleGraph Erdos548CriticalCore Erdos548StarForestSwapCore
open scoped Classical
namespace Erdos548StarForestPacking
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

def insideEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (induced G.edgeFinset Sym2.toFinset S).card

/-- The induced edge count increases by the number of neighbors in the old
set when a new vertex is inserted. -/
theorem insideEdges_insert {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (z : V) (hz : z ∉ S) :
    insideEdges G (insert z S) = insideEdges G S + (S.filter (G.Adj z)).card := by
  classical
  have hdel : insert z S \ {z} = S := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hz]
  have hflt : (insert z S).filter (G.Adj z) = S.filter (G.Adj z) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨(rfl | hv),hadj⟩
      · exact (G.irrefl hadj).elim
      · exact ⟨hv,hadj⟩
    · rintro ⟨hv,hadj⟩
      exact ⟨Or.inr hv,hadj⟩
  have hinc := incident_singleton_card G (insert z S) z (by simp)
  rw [hflt] at hinc
  have hsub : induced G.edgeFinset Sym2.toFinset S ⊆
      induced G.edgeFinset Sym2.toFinset (insert z S) :=
    induced_mono _ _ (Finset.subset_insert z S)
  have hsum : (incident G.edgeFinset Sym2.toFinset (insert z S) {z}).card +
      (induced G.edgeFinset Sym2.toFinset S).card =
      (induced G.edgeFinset Sym2.toFinset (insert z S)).card := by
    unfold incident
    rw [hdel]
    exact Finset.card_sdiff_add_card_eq_card hsub
  dsimp [insideEdges]
  omega

/-- A nonadjacent improving pair strictly decreases the internal edge count
when its first vertex is replaced by the second. -/
theorem insideEdges_swap_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (c z : V)
    (hc : c ∈ C) (hz : z ∉ C) (hn : ¬ G.Adj c z)
    (hless : (C.filter (G.Adj z)).card < (C.filter (G.Adj c)).card) :
    insideEdges G (insert z (C.erase c)) < insideEdges G C := by
  classical
  have hz' : z ∉ C.erase c := by simp [hz]
  have hc' : c ∉ C.erase c := by simp
  have h1 := insideEdges_insert G (C.erase c) z hz'
  have h2 := insideEdges_insert G (C.erase c) c hc'
  rw [Finset.insert_erase hc] at h2
  have hcz : (C.erase c).filter (G.Adj z) = C.filter (G.Adj z) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hv⟩,hadj⟩; exact ⟨hv,hadj⟩
    · rintro ⟨hv,hadj⟩
      refine ⟨⟨?_,hv⟩,hadj⟩
      intro hvc
      subst v
      exact hn hadj.symm
  have hcc : (C.erase c).filter (G.Adj c) = C.filter (G.Adj c) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hv⟩,hadj⟩; exact ⟨hv,hadj⟩
    · rintro ⟨hv,hadj⟩
      refine ⟨⟨?_,hv⟩,hadj⟩
      intro hvc
      subst v
      exact G.irrefl hadj
  rw [hcz] at h1
  rw [hcc] at h2
  omega


/-- Pack prescribed stars with their centers in `R`.  The leaf slots are
indexed by `I`, `parent` records which of the `t` centers owns each slot,
and every center must own at least one slot.  Only vertices in `R` need
large degree, and leaves may lie anywhere outside the selected centers. -/
theorem star_forest_packing {I V : Type} [Fintype I] [Fintype V]
    [DecidableEq I] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (parent : I → Fin t) (hsurj : Function.Surjective parent)
    (R : Finset V) (hR : Fintype.card I + t ≤ R.card)
    (hdeg : ∀ v ∈ R, Fintype.card I ≤ G.degree v) :
    ∃ (f : Fin t → V) (g : I → V),
      Function.Injective f ∧ Function.Injective g ∧
      (∀ i, f i ∈ R) ∧ (∀ i j, f i ≠ g j) ∧
      (∀ j, G.Adj (f (parent j)) (g j)) := by
  classical
  let candidates : Finset (Finset V) := R.powerset.filter (fun C => C.card = t)
  have hcan : candidates.Nonempty := by
    obtain ⟨C,hCR,hCt⟩ := Finset.exists_subset_card_eq (show t ≤ R.card by omega)
    exact ⟨C,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCR,hCt⟩⟩
  obtain ⟨C,hC,hmin⟩ := Finset.exists_min_image candidates (insideEdges G) hcan
  have hCR : C ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  have hCt : C.card = t := (Finset.mem_filter.mp hC).2
  let e : Fin t ≃ ↥C := (Fintype.equivFinOfCardEq (show Fintype.card ↥C = t by
    simpa using hCt)).symm
  let f : Fin t → V := fun i => (e i).val
  have hfinj : Function.Injective f := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hfC : ∀ i, f i ∈ C := fun i => (e i).property
  let p : I → V := fun i => f (parent i)
  have hpC : ∀ i, p i ∈ C := fun i => hfC (parent i)
  have hpsurj : ∀ c ∈ C, ∃ i, p i = c := by
    intro c hc
    let cc : ↥C := ⟨c,hc⟩
    obtain ⟨i,hi⟩ := hsurj (e.symm cc)
    refine ⟨i,?_⟩
    dsimp [p,f]
    rw [hi,Equiv.apply_symm_apply]
  let choices : I → Finset V := fun i => G.neighborFinset (p i) \ C
  have hHall : ∀ S : Finset I, S.card ≤ (S.biUnion choices).card := by
    by_contra hn
    push Not at hn
    obtain ⟨S,hS⟩ := hn
    have hR' : Fintype.card I + C.card ≤ R.card := by omega
    obtain ⟨c,hcC,z,hzR,hzC,hnadj,hlt⟩ :=
      failed_hall_has_improving_pair G R C p hCR hpC hpsurj hR' hdeg S hS
    let C' := insert z (C.erase c)
    have hC'R : C' ⊆ R := Finset.insert_subset hzR (Finset.erase_subset c C |>.trans hCR)
    have hC'card : C'.card = t := by
      have hz' : z ∉ C.erase c := by simp [hzC]
      have he := Finset.card_erase_add_one hcC
      rw [show C' = insert z (C.erase c) from rfl,Finset.card_insert_of_notMem hz']
      omega
    have hC'can : C' ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC'R,hC'card⟩
    have hle := hmin C' hC'can
    have hlt' : insideEdges G C' < insideEdges G C :=
      insideEdges_swap_lt G C c z hcC hzC hnadj hlt
    omega
  obtain ⟨g,hginj,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hHall
  refine ⟨f,g,hfinj,hginj,?_,?_,?_⟩
  · intro i; exact hCR (hfC i)
  · intro i j he
    have hgC : g j ∉ C := (Finset.mem_sdiff.mp (hg j)).2
    apply hgC
    simpa [he] using hfC i
  · intro j
    exact (G.mem_neighborFinset (p j) (g j)).mp (Finset.mem_sdiff.mp (hg j)).1

#print axioms insideEdges_insert
#print axioms insideEdges_swap_lt
#print axioms star_forest_packing
end Erdos548StarForestPacking
