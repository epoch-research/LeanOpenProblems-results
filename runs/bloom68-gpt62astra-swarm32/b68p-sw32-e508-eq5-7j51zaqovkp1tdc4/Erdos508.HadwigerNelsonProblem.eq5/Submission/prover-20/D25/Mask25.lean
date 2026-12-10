import Submission.D25.CompPieces25

/-!
# Continuous masks for closed edge loci

A mask singles out one point of a finite set, vanishes on a prescribed closed
set, and takes only the values `0` and `1` on a closed locus `E`. Outside `E`
it need not be locally constant.
-/

namespace Mask25

open Set

variable {X : Type*}

/-- The four required values/constraints of a mask centered at `p`. -/
def IsMask [TopologicalSpace X] (p : X) (S : Finset X) (B E : Set X) (f : C(X, ℝ)) : Prop :=
  f p = 1 ∧ (∀ q ∈ S, q ≠ p → f q = 0) ∧ (∀ x ∈ B, f x = 0) ∧
    ∀ x ∈ E, f x = 0 ∨ f x = 1

variable [MetricSpace X] [CompactSpace X]

/-- Find the closed one-set `P` away from the forbidden set `D`, with the rest
of `E` closed in the ambient space. If `p ∉ E`, just take `P = {p}`. -/
private theorem exists_one_piece {E D : Set X} {p : X}
    (hE : IsClosed E) (hc : connectedComponentIn E p ⊆ {p}) (hD : IsClosed D) (hpD : p ∉ D) :
    ∃ P : Set X, p ∈ P ∧ P ⊆ Dᶜ ∧ IsClosed P ∧ IsClosed (E \ P) := by
  by_cases hpE : p ∈ E
  · have heq := hc.antisymm (singleton_subset_iff.mpr (mem_connectedComponentIn hpE))
    obtain ⟨P, hpP, hsub, hP, hrel, _⟩ :=
      CompPieces25.exists_compact_clopen_piece_of_singleton_component hE.isCompact hpE heq
        (hD.isOpen_compl.mem_nhds hpD)
    exact ⟨P, hpP, fun _ hx ↦ (hsub hx).2, hP.isClosed,
      (hE.inter_preimage_val_iff (t := Pᶜ)).mp hrel.isOpen.isClosed_compl⟩
  · exact ⟨{p}, mem_singleton p, singleton_subset_iff.mpr hpD, isClosed_singleton,
      by rwa [sdiff_singleton_eq_self hpE]⟩

variable {S : Finset X} {B E : Set X} {p : X}

/-- A mask exists whenever the component of `p` in `E` is contained in `{p}`.
In particular, membership of `p` in `E` is not required. -/
theorem exists_mask (hp : p ∈ S) (hB : IsClosed B) (hBS : Disjoint B (S : Set X))
    (hE : IsClosed E) (hc : connectedComponentIn E p ⊆ {p}) :
    ∃ f : C(X, ℝ), IsMask p S B E f := by
  classical
  let D : Set X := B ∪ (S.erase p : Set X)
  have hD : IsClosed D := hB.union (S.erase p).finite_toSet.isClosed
  have hpD : p ∉ D := by
    rintro (h | h)
    · exact disjoint_left.mp hBS h hp
    · exact Finset.notMem_erase p S h
  obtain ⟨P, hpP, hsub, hP, hrest⟩ := exists_one_piece hE hc hD hpD
  have hd : Disjoint (D ∪ (E \ P)) P := by
    apply disjoint_left.mpr
    rintro x (hxD | ⟨_, hxP⟩) h
    · exact hsub h hxD
    · exact hxP h
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed (hD.union hrest) hP hd
  refine ⟨f, hf1 hpP, ?_, fun x hx ↦ hf0 (Or.inl (Or.inl hx)), ?_⟩
  · intro q hq hqp
    exact hf0 (Or.inl (Or.inr (Finset.mem_erase.mpr ⟨hqp, hq⟩)))
  · intro x hx
    by_cases hxP : x ∈ P
    · exact Or.inr (hf1 hxP)
    · exact Or.inl (hf0 (Or.inr ⟨hx, hxP⟩))

variable {W : Type*} {G : X → SimpleGraph W}

/-- Specialize the mask to the closed locus where `a` and `b` are adjacent.
The vertex type `W` can be finite, but finiteness is not needed. -/
theorem exists_edge_mask {a b : W} (hp : p ∈ S) (hB : IsClosed B) (hBS : Disjoint B (S : Set X))
    (hG : ∀ i j, IsClosed {x | (G x).Adj i j})
    (hc : connectedComponentIn {x | (G x).Adj a b} p ⊆ {p}) :
    ∃ f : C(X, ℝ), IsMask p S B {x | (G x).Adj a b} f :=
  exists_mask hp hB hBS (hG a b) hc

/-- Choose a mask for every blocked arm `(p, a, b)`, i.e. every nonedge of
`A p`. No component hypothesis is imposed on edges of `A p`: their assigned
continuous map is identically zero. -/
theorem exists_blocker_assignment (A : S → SimpleGraph W) (hB : IsClosed B)
    (hBS : Disjoint B (S : Set X)) (hG : ∀ a b, IsClosed {x | (G x).Adj a b})
    (hc : ∀ (p : S) (a b : W), ¬ (A p).Adj a b →
      connectedComponentIn {x | (G x).Adj a b} (p : X) ⊆ {(p : X)}) :
    ∃ f : S → W → W → C(X, ℝ), ∀ (p : S) (a b : W),
      (¬ (A p).Adj a b → IsMask (p : X) S B {x | (G x).Adj a b} (f p a b)) ∧
      ((A p).Adj a b → f p a b = 0) := by
  classical
  choose g hg using fun (p : S) (a b : W) (h : ¬ (A p).Adj a b) ↦
    exists_edge_mask p.property hB hBS hG (hc p a b h)
  refine ⟨fun p a b ↦ if h : (A p).Adj a b then 0 else g p a b h, ?_⟩
  intro p a b
  constructor
  · intro h
    simpa only [dif_neg h] using hg p a b h
  · intro h
    exact dif_pos h

end Mask25
