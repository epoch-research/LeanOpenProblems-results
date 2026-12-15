import Submission.Obstructions
import Submission.Signals

/-!
# Certificates in a putative counterexample family

If the polynomial bound fails, it still fails on a hereditary class with a uniform
bound on the number of points without small adjacency certificates. The bound uses
the homogeneous number of the subgraph of *uncertified* points only.
-/

namespace Erdos61

open SimpleGraph Function Finset

namespace Obstruction

variable {S : Set Obstruction} {X V : Type}

private lemma forces_pair (G : SimpleGraph (Fin 2)) : Forces S G := by
  classical
  refine ⟨∅,by simp,1,?_⟩
  intro U _ B _ hb
  rw [pow_one] at hb
  have hp : homSize B < Fintype.card U := by unfold size at hb; omega
  have h : ∃ x y, x ≠ y ∧ (B.Adj x y ↔ G.Adj 0 1) := by
    by_contra hn
    by_cases he : G.Adj 0 1
    · have hi : B.IsIndepSet (↑(univ : Finset U) : Set U) := by
        intro x _ y _ hxy hx
        exact hn ⟨x,y,hxy,iff_of_true hx he⟩
      have ht : Fintype.card U ≤ B.indepNum := by simpa using hi.card_le_indepNum
      exact (not_lt_of_ge (le_max_of_le_left ht)) hp
    · have hi : B.IsClique (↑(univ : Finset U) : Set U) := by
        intro x _ y _ hxy
        by_contra hx
        exact hn ⟨x,y,hxy,iff_of_false hx he⟩
      have ht : Fintype.card U ≤ B.cliqueNum := by simpa using hi.card_le_cliqueNum
      exact (not_lt_of_ge (le_max_of_le_right ht)) hp
  obtain ⟨x,y,hxy,he⟩ := h
  let f (i : Fin 2) := if i = 0 then x else y
  have hf : Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,hxy,hxy.symm]
  refine ⟨⟨f,hf⟩,?_⟩
  ext i j
  change G.Adj i j ↔ B.Adj (f i) (f j)
  fin_cases i <;> fin_cases j <;> simp [f]
  · exact he.symm
  · rw [G.adj_comm,B.adj_comm]; exact he.symm

lemma mixed (hs : Bad S) {A : SimpleGraph X} [Finite X] (ha : ofGraph A ∈ S) :
    (age hs ha).Mixed := by
  let G : SimpleGraph (Fin 2) := ⊤
  let B : SimpleGraph (Fin 2) := ⊥
  refine ⟨Fin 2 × Fin 2,inferInstance,lexGraph G B,
    (forces_pair G).lex (forces_pair B),(0,0),(1,0),(0,1),?_⟩
  simp [lexGraph,G,B]

lemma deleted {X : Type} {A : SimpleGraph X} [Fintype X] (ha : ¬Forces S A) :
    ∃ (I : Type) (_ : Fintype I) (H : SimpleGraph I) (v : I),
      ¬Forces S H ∧ Forces S (H.comap (Embedding.subtype (· ≠ v))) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact (ha (forces_empty A)).elim
  | inr h =>
    obtain ⟨x⟩ := h
    by_cases hp : Forces S (A.comap (Embedding.subtype (· ≠ x)))
    · exact ⟨X,inferInstance,A,x,ha,hp⟩
    · exact deleted hp
termination_by Fintype.card X
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := x) (by simp)

/-- Avoiding finitely many patterns ensures all induced subgraphs of a specified fixed
order belong to the class of forced graphs. -/
lemma finite_control (hS : Maximal Bad S) (X : Type) [Fintype X] :
    ∃ s : Finset Obstruction, ↑s ⊆ S ∧
      ∀ {V : Type} {G : SimpleGraph V}, Avoids G s → ∀ f : X ↪ V, Forces S (G.comap f) := by
  classical
  let t : Finset (SimpleGraph X) := {A | ¬Forces S A}
  refine ⟨t.image ofGraph,?_,?_⟩
  · intro r hr
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hr
    exact mem_of_not_forced hS (mem_filter.mp hb).2
  · intro V G hg f
    by_contra hn
    exact hg _ (mem_image.mpr ⟨G.comap f,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩) ⟨f,rfl⟩

end Obstruction

open Obstruction

/-- For any sample `T` and any vertex `y`, every subset of the uncertified sample points
has size at most polynomial in its own homogeneous number. -/
def SignalBound {V : Type} (G : SimpleGraph V) (m d : ℕ) : Prop :=
  ∀ (T : Finset V) (y : V) (U : Finset V), U ⊆ T →
    (∀ x ∈ U, x ≠ y ∧ ¬Certified G T m x y) →
    #U ≤ size (G.comap (Embedding.subtype (· ∈ U))) ^ d

namespace Obstruction

/-- Extract a finite list of restrictions sufficient for the uniform certificate bound. -/
lemma control_signals {S : Set Obstruction} (hS : Maximal Bad S) {X : Type} [Fintype X]
    {A : SimpleGraph X} (ha : ofGraph A ∈ S) :
    ∃ (m d : ℕ) (s : Finset Obstruction), ↑s ⊆ S ∧ ∀ {V : Type} (G : SimpleGraph V),
      Avoids G s → SignalBound G m d := by
  classical
  let C := age hS.1 ha
  obtain ⟨I,hI,H,v,hH,hP⟩ := deleted (not_forced hS.1 ha)
  let P := H.comap (Embedding.subtype (· ≠ v))
  obtain ⟨Y,hY,B,hB,hb⟩ := C.signal_pattern (mixed hS.1 ha) (P := P) hP
  obtain ⟨s,hs,d,hd⟩ := (show Forces S B from hB)
  obtain ⟨t,ht,ht'⟩ := finite_control hS Y
  refine ⟨Fintype.card Y,d,insert (ofGraph H) (s ∪ t),?_,?_⟩
  · rw [coe_insert,coe_union]
    exact Set.insert_subset (mem_of_not_forced hS hH) (Set.union_subset hs ht)
  intro V G hG T y U hU hu
  by_contra! hn
  let e := Embedding.subtype (· ∈ U)
  have hs' : Avoids G (s ∪ t) := hG.mono (subset_insert _ _)
  obtain ⟨f,hf⟩ := hd (G.comap e) ((hs'.mono subset_union_left).pull e)
    (by rwa [Fintype.card_coe])
  have ht'' := ht' (hs'.mono subset_union_right)
  have hw := hb (G := G) ht'' T y (f.trans e) hf
    (fun w => ⟨hU (f w).property,hu _ (f w).property⟩) (fun i => decide (H.Adj i.val v))
  exact hG _ (mem_insert_self _ _) (WithTrace.embed H v (by simp) hw)

end Obstruction

/-- A failure for `A` gives arbitrarily bad counterexamples with the same constants in
the signal bound, even when the bound is required on every induced subgraph. -/
theorem signals_of_failure {X : Type} [Fintype X] {A : SimpleGraph X} (ha : ¬FiniteBound A) :
    ∃ m d : ℕ, ∀ b : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      ¬Contains G A ∧ size G ^ b < Fintype.card V ∧
      ∀ {U : Type} (e : U ↪ V), SignalBound (G.comap e) m d := by
  classical
  obtain ⟨S,hs,hS⟩ := maximal_bad (bad_of_failure ha)
  have ha' : ofGraph A ∈ S := hs (Set.mem_singleton _)
  obtain ⟨m,d,s,hs',hd⟩ := control_signals hS ha'
  refine ⟨m,d,?_⟩
  intro b
  have he : ↑(insert (ofGraph A) s) ⊆ S := by
    rw [coe_insert]; exact Set.insert_subset ha' hs'
  obtain ⟨V,hV,G,hG,hg⟩ := hS.1 _ he b
  exact ⟨V,hV,G,hG _ (mem_insert_self _ _),hg,
    fun e => hd _ ((hG.mono (subset_insert _ _)).pull e)⟩

end Erdos61
