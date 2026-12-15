import Submission.LocalConflictExtension
import Submission.TreeCountBasic

/-!
# Extending jointly clean tree copies at a leaf

The extension is non-induced and handles arbitrary symmetric local vertex
and edge relations.  Only the physical edges already used by the partial
copy have to be excluded at the new neighbor.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictTree

open E571EdgeConflict E571VertexEdgeConflict E571LocalConflictExtension E571TreeCount

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)

/-- Physical edges used by a finite pattern under a vertex map. -/
noncomputable def usedEdges (T : SimpleGraph W) (f : W → V) : Finset (Sym2 V) :=
  T.edgeFinset.image (Sym2.map f)

theorem edge_mem_usedEdges (T : SimpleGraph W) (f : W → V) {a b : W} (hab : T.Adj a b) :
    s(f a,f b) ∈ usedEdges T f := by
  apply Finset.mem_image.mpr
  refine ⟨s(a,b), SimpleGraph.mem_edgeFinset.mpr ((T.mem_edgeSet).mpr hab), ?_⟩
  exact Sym2.map_mk f a b

theorem usedEdges_mem_host (T : SimpleGraph W) (f : T.Copy G) :
    ∀ e ∈ usedEdges T f, e ∈ G.edgeSet := by
  intro e he
  obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp he
  rw [← heq]
  induction e0 using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk]
    exact (G.mem_edgeSet).mpr (f.toHom.map_adj ((T.mem_edgeSet).mp
      (SimpleGraph.mem_edgeFinset.mp he0)))

theorem card_usedEdges_le (T : SimpleGraph W) (f : W → V) :
    (usedEdges T f).card ≤ T.edgeFinset.card := Finset.card_image_le

/-- A jointly clean copy whose images all lie in the host support. -/
def SupportedJointCopy (T : SimpleGraph W) : Prop :=
  ∃ f : T.Copy G,
    (∀ w, f w ∈ G.support) ∧
    (∀ a b, a ≠ b → ¬ RV (f a) (f b)) ∧
    (∀ a b c d, T.Adj a b → T.Adj c d →
      s(f a,f b) ≠ s(f c,f d) → ¬ RE s(f a,f b) s(f c,f d))

theorem joint_of_supported {T : SimpleGraph W} (h : SupportedJointCopy G RV RE T) :
    JointCleanCopy G RV RE T := by
  obtain ⟨f, _, hv, he⟩ := h
  exact ⟨f, hv, he⟩

/-- An unused safe neighbor extends a supported jointly clean copy of the
leaf-deleted pattern to a supported jointly clean copy of the full pattern. -/
theorem extendLeaf_supported (T : SimpleGraph W) (v : W) (u : Rest v)
    (huniq : ∀ w, T.Adj v w → w = u.1)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (f : (T.induce ({v}ᶜ : Set W)).Copy G)
    (hsupp : ∀ w, f w ∈ G.support)
    (hv : ∀ a b, a ≠ b → ¬ RV (f a) (f b))
    (he : ∀ a b c d, (T.induce ({v}ᶜ : Set W)).Adj a b →
      (T.induce ({v}ᶜ : Set W)).Adj c d → s(f a,f b) ≠ s(f c,f d) →
        ¬ RE s(f a,f b) s(f c,f d))
    (x : V) (hnear : G.Adj (f u) x)
    (hunused : x ∉ (univ : Finset (Rest v)).image f)
    (hvnew : ∀ z ∈ (univ : Finset (Rest v)).image f, ¬ RV z x)
    (henew : ∀ e ∈ usedEdges (T.induce ({v}ᶜ : Set W)) f, ¬ RE e s(f u,x)) :
    SupportedJointCopy G RV RE T := by
  classical
  let T' := T.induce ({v}ᶜ : Set W)
  have hf : (f : Rest v → V) ∈ copies T' G :=
    (mem_copies T' G f).mpr ⟨f.injective, fun _ _ h => f.toHom.map_adj h⟩
  have hx : x ∈ G.neighborFinset (f u) \ (univ : Finset (Rest v)).image f :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hnear, hunused⟩
  let g : W → V := extendLeaf v f x
  have hg : g ∈ copies T G := by
    apply extendLeaf_mem_copies T G v u huniq hf
    convert! hx
  let gc : T.Copy G := (copiesEquiv T G) ⟨g, hg⟩
  have hshape (a b : W) (hab : T.Adj a b) :
      s(g a,g b) = s(f u,x) ∨ ∃ a' b' : Rest v,
        T'.Adj a' b' ∧ s(g a,g b) = s(f a',f b') := by
    by_cases ha : a = v
    · subst a
      have hbu : b = u.1 := huniq b hab
      subst b
      left
      simp only [g, extendLeaf_at, extendLeaf_rest]
      exact Sym2.eq_swap
    · by_cases hb : b = v
      · subst b
        have hau : a = u.1 := huniq a hab.symm
        subst a
        left
        simp only [g, extendLeaf_at, extendLeaf_rest]
      · let a' : Rest v := ⟨a, by simpa using ha⟩
        let b' : Rest v := ⟨b, by simpa using hb⟩
        right
        refine ⟨a', b', hab, ?_⟩
        simp [g, extendLeaf, ha, hb, a', b']
  refine ⟨gc, ?_, ?_, ?_⟩
  · intro a
    change g a ∈ G.support
    by_cases ha : a = v
    · subst a
      simpa [g] using hnear.mem_support_right
    · let a' : Rest v := ⟨a, by simpa using ha⟩
      simpa [g, extendLeaf, ha, a'] using hsupp a'
  · intro a b hab
    change ¬ RV (g a) (g b)
    by_cases ha : a = v
    · by_cases hb : b = v
      · exact (hab (ha.trans hb.symm)).elim
      · subst a
        let b' : Rest v := ⟨b, by simpa using hb⟩
        have hmem : f b' ∈ (univ : Finset (Rest v)).image f :=
          Finset.mem_image.mpr ⟨b', Finset.mem_univ _, rfl⟩
        have hgood := hvnew (f b') hmem
        intro hrel
        apply hgood
        apply hsymV.symm _ _
        simpa [g, extendLeaf, hb, b'] using hrel
    · by_cases hb : b = v
      · subst b
        let a' : Rest v := ⟨a, by simpa using ha⟩
        have hmem : f a' ∈ (univ : Finset (Rest v)).image f :=
          Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩
        have hgood := hvnew (f a') hmem
        simpa [g, extendLeaf, ha, a'] using hgood
      · let a' : Rest v := ⟨a, by simpa using ha⟩
        let b' : Rest v := ⟨b, by simpa using hb⟩
        have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
        simpa [g, extendLeaf, ha, hb, a', b'] using hv a' b' hab'
  · intro a b c d hab hcd hne hrel
    change s(g a,g b) ≠ s(g c,g d) at hne
    change RE s(g a,g b) s(g c,g d) at hrel
    rcases hshape a b hab with hnew₁ | ⟨a', b', hab', hold₁⟩
    · rcases hshape c d hcd with hnew₂ | ⟨c', d', hcd', hold₂⟩
      · rw [hnew₁, hnew₂] at hne
        exact hne rfl
      · rw [hnew₁, hold₂] at hrel
        exact henew _ (edge_mem_usedEdges T' f hcd') (hsymE.symm _ _ hrel)
    · rcases hshape c d hcd with hnew₂ | ⟨c', d', hcd', hold₂⟩
      · rw [hold₁, hnew₂] at hrel
        exact henew _ (edge_mem_usedEdges T' f hab') hrel
      · rw [hold₁, hold₂] at hne hrel
        exact he a' b' c' d' hab' hcd' hne hrel

end E571ConflictTree
