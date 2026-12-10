import Submission.OnlinePairing.Step

/-!
# Online bipartite pairing representation

Finite induction processes each right-side vertex exactly once. The paid
ledger and the residual properly colored simple auxiliary graph partition
all original edges, with a uniform linear paid budget.
-/

namespace OnlinePairing

open SimpleGraph ColoredLift
open scoped Classical

set_option maxHeartbeats 1000000

variable {A W : Type*}

/-- The original edges whose right endpoint has already been processed. -/
def processedGraph (N : W → Finset A) (s : Finset W) : SimpleGraph (A ⊕ W) where
  Adj
    | .inl a, .inr w => a ∈ N w ∧ w ∈ s
    | .inr w, .inl a => a ∈ N w ∧ w ∈ s
    | _, _ => False
  symm.symm := by rintro (a | w) (b | z) <;> simp
  loopless.irrefl := by rintro (a | w) <;> simp

@[simp] lemma processed_empty (N : W → Finset A) : processedGraph N ∅ = ⊥ := by
  ext (a | w) (b | z) <;> simp [processedGraph]

@[simp] lemma processed_univ [Fintype W] (N : W → Finset A) :
    processedGraph N Finset.univ = bipartiteGraph N := by
  ext (a | w) (b | z) <;> simp [processedGraph, bipartiteGraph]

lemma processed_insert (N : W → Finset A) (s : Finset W) (w : W) :
    processedGraph N (insert w s) = processedGraph N s ⊔ star (N w) w := by
  ext (a | z) (b | t) <;> simp [processedGraph, star] <;> aesop

lemma processed_disjoint_star (N : W → Finset A) {s : Finset W} {w : W}
    (hw : w ∉ s) (S : Finset A) : Disjoint (processedGraph N s) (star S w) := by
  apply SimpleGraph.disjoint_left.mpr
  rintro (a | z) (b | t) h₁ h₂
  · exact h₁.elim
  · exact hw (h₂.2 ▸ h₁.2)
  · exact hw (h₂.2 ▸ h₁.2)
  · exact h₁.elim

/-- The full induction invariant, including the exact original-edge ledger. -/
theorem exists_partial [Fintype A] [Fintype W] [Nonempty W]
    (N : W → Finset A) (s : Finset W) :
    ∃ (H : SimpleGraph A) (c : Sym2 A → W) (R : SimpleGraph (A ⊕ W)),
      Proper H c ∧ UsesColors H c s ∧ Paid R ((cycleBudget + 1) * s.card) ∧
      Disjoint R (graph H c) ∧ R ⊔ graph H c = processedGraph N s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let c : Sym2 A → W := fun _ => Classical.choice inferInstance
    refine ⟨⊥, c, ⊥, ?_, ?_, ?_, ?_, ?_⟩
    · intro e f he
      simp at he
    · intro e he
      simp at he
    · simpa using (Paid.empty (V := A ⊕ W))
    · simp
    · simp
  | @insert w s hw ih =>
    obtain ⟨H, c, R, hp, hu, hPaid, hd, hcover⟩ := ih
    obtain ⟨H', c', E, hp', hu', hPaid', hd', hcover'⟩ :=
      step H c s w (N w) hp hu hw
    have hRle : R ≤ processedGraph N s := by rw [← hcover]; exact le_sup_left
    have hRG : Disjoint R (graph H c ⊔ star (N w) w) := by
      rw [disjoint_sup_right]
      exact ⟨hd, (processed_disjoint_star N hw (N w)).mono_left hRle⟩
    have hEle : E ≤ graph H c ⊔ star (N w) w := by rw [← hcover']; exact le_sup_left
    have hLle : graph H' c' ≤ graph H c ⊔ star (N w) w := by
      rw [← hcover']; exact le_sup_right
    refine ⟨H', c', R ⊔ E, hp', hu', ?_, ?_, ?_⟩
    · have hh := hPaid.union hPaid' (hRG.mono_right hEle)
      simpa only [Finset.card_insert_of_notMem hw, Nat.mul_add, Nat.mul_one] using hh
    · rw [disjoint_sup_left]
      exact ⟨hRG.mono_right hLle, hd'⟩
    · calc
        (R ⊔ E) ⊔ graph H' c' = R ⊔ (E ⊔ graph H' c') := sup_assoc _ _ _
        _ = R ⊔ (graph H c ⊔ star (N w) w) := by rw [hcover']
        _ = processedGraph N s ⊔ star (N w) w := by rw [← sup_assoc, hcover]
        _ = processedGraph N (insert w s) := (processed_insert N s w).symm

/-- Total-color form, convenient when the right side is inhabited. -/
theorem exists_representation_total [Fintype A] [Fintype W] [Nonempty W]
    (N : W → Finset A) :
    ∃ (H : SimpleGraph A) (c : Sym2 A → W) (R : SimpleGraph (A ⊕ W)),
      Proper H c ∧ Paid R ((cycleBudget + 1) * Fintype.card W) ∧
      Disjoint R (graph H c) ∧ R ⊔ graph H c = bipartiteGraph N ∧
      graph H c ≤ bipartiteGraph N ∧
      ∀ a, H.degree a ≤ (bipartiteGraph N).degree (.inl a) := by
  classical
  obtain ⟨H, c, R, hp, _, hPaid, hd, hcover⟩ := exists_partial N Finset.univ
  rw [processed_univ] at hcover
  have hle : graph H c ≤ bipartiteGraph N := by rw [← hcover]; exact le_sup_right
  exact ⟨H, c, R, hp, by simpa using hPaid, hd, hcover, hle,
    degree_le_of_lift_le hp hle⟩

/-- Edge-subtype properness. This is definitionally the same predicate used
by the colored-lift cleanup API, without requiring that cleanup module. -/
def ProperEdgeColors (H : SimpleGraph A) (c : H.edgeSet → W) : Prop :=
  ∀ (e f : H.edgeSet) (a : A), a ∈ e.val → a ∈ f.val → c e = c f → e = f

lemma edgeColorGraph_bot (c : (⊥ : SimpleGraph A).edgeSet → W) :
    edgeColorGraph ⊥ c = ⊥ := by
  ext (a | w) (b | z) <;> simp [edgeColorGraph]

lemma bipartiteGraph_of_isEmpty_right [IsEmpty W] (N : W → Finset A) :
    bipartiteGraph N = ⊥ := by
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b => rfl
    | inr w => exact isEmptyElim w
  | inr w => exact isEmptyElim w

/-- **Online pairing representation.** The paid graph and the incidence lift
of a simple, properly colored auxiliary graph form an exact edge-disjoint
partition of the original bipartite graph. The paid budget is absolute times
`|W|`; the auxiliary degrees are dominated by the original left degrees.
This theorem includes empty sides and makes no conditional invariant assumption. -/
theorem exists_representation [Fintype A] [Fintype W] (N : W → Finset A) :
    ∃ (H : SimpleGraph A) (c : H.edgeSet → W) (R : SimpleGraph (A ⊕ W)),
      ProperEdgeColors H c ∧ Paid R ((cycleBudget + 1) * Fintype.card W) ∧
      Disjoint R (edgeColorGraph H c) ∧ R ⊔ edgeColorGraph H c = bipartiteGraph N ∧
      edgeColorGraph H c ≤ bipartiteGraph N ∧
      ∀ a, H.degree a ≤ (bipartiteGraph N).degree (.inl a) := by
  classical
  cases isEmpty_or_nonempty W with
  | inl h =>
    let c : (⊥ : SimpleGraph A).edgeSet → W := fun e =>
      False.elim (by simpa using e.property)
    refine ⟨⊥, c, ⊥, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e
      exact (show False from by simpa using e.property).elim
    · exact Paid.empty.mono (Nat.zero_le _)
    · simp
    · simp [edgeColorGraph_bot, bipartiteGraph_of_isEmpty_right]
    · simp [edgeColorGraph_bot]
    · intro a
      simp
  | inr h =>
    obtain ⟨H, c, R, hp, hPaid, hd, hcover, hle, hdeg⟩ := exists_representation_total N
    refine ⟨H, fun e => c e.val, R, ?_, hPaid, ?_, ?_, ?_, hdeg⟩
    · intro e f a hae haf hc
      exact Subtype.ext (hp e.property f.property hae haf hc)
    · simpa only [edgeColorGraph_eq] using hd
    · simpa only [edgeColorGraph_eq] using hcover
    · simpa only [edgeColorGraph_eq] using hle

/-- Direct finite paid-piece ledger in the original graph. All paid pieces
are pairwise edge-disjoint and disjoint from the residual lift, and the union
is exactly the original edge set. -/
theorem exists_exact_ledger [Fintype A] [Fintype W] (N : W → Finset A) :
    ∃ (H : SimpleGraph A) (c : H.edgeSet → W) (D : Finset (bipartiteGraph N).Subgraph),
      ProperEdgeColors H c ∧
      (∀ K ∈ D, GoodPiece K) ∧
      (D : Set (bipartiteGraph N).Subgraph).PairwiseDisjoint (fun K => K.edgeSet) ∧
      (∀ K ∈ D, Disjoint K.edgeSet (edgeColorGraph H c).edgeSet) ∧
      (⋃ K ∈ D, K.edgeSet) ∪ (edgeColorGraph H c).edgeSet = (bipartiteGraph N).edgeSet ∧
      D.card ≤ (cycleBudget + 1) * Fintype.card W ∧
      edgeColorGraph H c ≤ bipartiteGraph N ∧
      ∀ a, H.degree a ≤ (bipartiteGraph N).degree (.inl a) := by
  classical
  obtain ⟨H, c, R, hp, ⟨D, hgood, hdec, hcard⟩, hd, hcover, hle, hdeg⟩ :=
    exists_representation N
  have hR : R ≤ bipartiteGraph N := by rw [← hcover]; exact le_sup_left
  let D' := D.image (Subgraph.liftLE hR)
  have hUnion : (⋃ K ∈ D', K.edgeSet) = R.edgeSet := by
    ext e
    constructor
    · intro he
      obtain ⟨K, hK, he⟩ := Set.mem_iUnion₂.mp he
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
      exact J.edgeSet_subset he
    · intro he
      rw [← hdec.2] at he
      obtain ⟨J, hJ, he⟩ := Set.mem_iUnion₂.mp he
      exact Set.mem_iUnion₂.mpr ⟨J.liftLE hR, Finset.mem_image.mpr ⟨J, hJ, rfl⟩, he⟩
  refine ⟨H, c, D', hp, ?_, ?_, ?_, ?_, ?_, hle, hdeg⟩
  · intro K hK
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
    exact (hgood J hJ).liftLE hR
  · intro K hK L hL hne
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hL
    exact hdec.1 hJ hI (fun hij => hne (congrArg (Subgraph.liftLE hR) hij))
  · intro K hK
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
    exact (SimpleGraph.disjoint_edgeSet.mpr hd).mono_left J.edgeSet_subset
  · rw [hUnion, ← SimpleGraph.edgeSet_sup, hcover]
  · exact Finset.card_image_le.trans hcard

end OnlinePairing
