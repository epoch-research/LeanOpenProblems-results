import Submission.Erdos548StarRichIncidence
import Submission.Erdos548StarTailCard
import Mathlib.Combinatorics.Hall.Basic

/-! Hall allocation of all leaves in a star-of-stars once the host stem
vertices satisfy the degree-tail conditions.  The two host parts may overlap. -/
open Finset SimpleGraph Erdos548StarMajorization Erdos548StarTailCard
open scoped Classical BigOperators
namespace Erdos548StarLeafHall
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- If the i-th stem has more than the i-th branch-tail number of neighbors,
then all leaves can be matched to distinct neighbors, avoiding the root. -/
theorem allocate_star_leaves {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (B : Finset W) (b : W) (hb : b ∈ B)
    (p : ℕ) (r : ℕ → ℕ) (f : Fin p → W)
    (hstem : ∀ i, G.Adj b (f i))
    (hrich : ∀ i : Fin p, branchTail r p i.val < (B.filter (G.Adj (f i))).card) :
    ∃ g : (Σ i : Fin p, Fin (r i.val)) → W, Function.Injective g ∧
      (∀ z, g z ∈ B ∧ g z ≠ b ∧ G.Adj (f z.1) (g z)) := by
  classical
  let Leaf := Σ i : Fin p, Fin (r i.val)
  let slots : Leaf → Finset W := fun z => (B.erase b).filter (G.Adj (f z.1))
  have hhall : ∀ X : Finset Leaf, X.card ≤ (X.biUnion slots).card := by
    intro X
    by_cases hX : X.Nonempty
    · let indices : Finset ℕ := X.image (fun z => z.1.val)
      have hIndices : indices.Nonempty := hX.image _
      let j : ℕ := indices.min' hIndices
      have hjmem : j ∈ indices := Finset.min'_mem indices hIndices
      obtain ⟨z,hz,hzj⟩ := Finset.mem_image.mp hjmem
      have hjle (v : Leaf) (hv : v ∈ X) : j ≤ v.1.val := by
        have hv' : v.1.val ∈ indices := Finset.mem_image.mpr ⟨v,hv,rfl⟩
        exact Finset.min'_le indices v.1.val hv'
      let I : Finset (Fin p) := Finset.univ.filter fun i => j ≤ i.val
      let all : Finset Leaf := I.sigma fun i => Finset.univ
      have hsub : X ⊆ all := by
        intro v hv
        apply Finset.mem_sigma.mpr
        refine ⟨?_,Finset.mem_univ _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjle v hv⟩
      have hXcard : X.card ≤ branchTail r p j := by
        have hh := Finset.card_le_card hsub
        have hallcard : all.card = branchTail r p j := tail_sigma_card p r j
        omega
      have hbN : b ∈ B.filter (G.Adj (f z.1)) :=
        Finset.mem_filter.mpr ⟨hb,(hstem z.1).symm⟩
      have hslotEq : slots z = (B.filter (G.Adj (f z.1))).erase b := by
        ext v
        simp only [slots,Finset.mem_filter,Finset.mem_erase]
        tauto
      have hNcard : branchTail r p j ≤ (slots z).card := by
        have hh := Finset.card_erase_add_one hbN
        have hd := hrich z.1
        rw [hslotEq]
        rw [hzj] at hd
        omega
      have hslotSub : slots z ⊆ X.biUnion slots := by
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨z,hz,hv⟩
      have hlarge := Finset.card_le_card hslotSub
      omega
    · have hX0 : X.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hX)
      omega
  obtain ⟨g,hginj,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hhall
  refine ⟨g,hginj,?_⟩
  intro z
  have hh := Finset.mem_filter.mp (hg z)
  have he := Finset.mem_erase.mp hh.1
  exact ⟨he.2,he.1,hh.2⟩

#print axioms allocate_star_leaves
end Erdos548StarLeafHall
