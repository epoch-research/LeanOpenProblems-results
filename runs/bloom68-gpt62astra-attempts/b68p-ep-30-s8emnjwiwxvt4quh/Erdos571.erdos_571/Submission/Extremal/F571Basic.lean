import Mathlib

/-! # The extremal number for a finite family of finite labelled graphs -/
namespace Family571
open SimpleGraph Fintype Finset Filter Asymptotics
noncomputable section
open Classical

/-- Different orders are allowed in one finset; the vertex type of a member is `Fin q`. -/
abbrev LGraph := Σ q : ℕ, SimpleGraph (Fin q)
abbrev Family := Finset LGraph

/-- Simultaneous avoidance, using non-induced copies. -/
def FamilyFree {V : Type*} (F : Family) (G : SimpleGraph V) : Prop := ∀ H ∈ F, H.2.Free G

lemma FamilyFree.of_copy {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W} {F : Family}
    (h : FamilyFree F G) (e : Copy K G) : FamilyFree F K :=
  fun H hH ⟨f⟩ ↦ h H hH ⟨e.comp f⟩

/-- A genuine finite maximum over all admissible graphs on exactly `n` vertices,
with value zero when there is no admissible host (as for Mathlib's `extremalNumber`). -/
def extremalNumberForFamily (n : ℕ) (F : Family) : ℕ :=
  (univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree F G).sup (#·.edgeFinset)

/-- Edge counts are independent of the finite enumeration (e.g. after mapping a graph). -/
lemma edgeCard_irrel {V : Type*} (G : SimpleGraph V) (f g : Fintype G.edgeSet) :
    (@SimpleGraph.edgeFinset V G f).card = (@SimpleGraph.edgeFinset V G g).card := by
  rw [Subsingleton.elim f g]

lemma exists_attains {n : ℕ} {F : Family} (h : ∃ G : SimpleGraph (Fin n), FamilyFree F G) :
    ∃ G : SimpleGraph (Fin n), FamilyFree F G ∧ #G.edgeFinset = extremalNumberForFamily n F := by
  let S := univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree F G
  obtain ⟨K,hK⟩ := h
  have hS : S.Nonempty := ⟨K,mem_filter.mpr ⟨mem_univ _,hK⟩⟩
  obtain ⟨G,hG,hmax⟩ := S.exists_mem_eq_sup hS (fun K ↦ #K.edgeFinset)
  exact ⟨G,(mem_filter.mp hG).2,hmax.symm⟩

lemma edges_le_extremal {n : ℕ} {F : Family} {G : SimpleGraph (Fin n)} (h : FamilyFree F G) :
    #G.edgeFinset ≤ extremalNumberForFamily n F :=
  Finset.le_sup (f := fun K : SimpleGraph (Fin n) ↦ #K.edgeFinset) (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma extremal_le_iff {n m : ℕ} {F : Family} : extremalNumberForFamily n F ≤ m ↔
    ∀ G : SimpleGraph (Fin n), FamilyFree F G → #G.edgeFinset ≤ m := by
  simp [extremalNumberForFamily, Finset.sup_le_iff]

lemma extremal_cast_le_iff {n : ℕ} {F : Family} {x : ℝ} (hx : 0 ≤ x) :
    (extremalNumberForFamily n F : ℝ) ≤ x ↔
      ∀ G : SimpleGraph (Fin n), FamilyFree F G → (#G.edgeFinset : ℝ) ≤ x := by
  simp_rw [← Nat.le_floor_iff hx, extremal_le_iff]

lemma extremal_le_member {F : Family} {H : LGraph} (hH : H ∈ F) (n : ℕ) :
    extremalNumberForFamily n F ≤ extremalNumber n H.2 := by
  apply extremal_le_iff.mpr
  intro G h
  simpa using card_edgeFinset_le_extremalNumber (h H hH)

@[simp] lemma extremal_singleton (H : LGraph) (n : ℕ) :
    extremalNumberForFamily n {H} = extremalNumber n H.2 := by
  simp [extremalNumberForFamily, FamilyFree, extremalNumber]

end
end Family571
