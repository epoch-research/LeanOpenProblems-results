import Submission.Proof.SectorGraph
import Mathlib.Data.Finset.Powerset

/-! Actual common-root witnesses. The complete bipartite copy is globally
injective: looplessness supplies cross-shore disjointness, not an assumption.
The outgoing relation can be cyclic, nonsymmetric, and unrelated to host edges. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Sector713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

abbrev Biclique (s t : ℕ) := completeBipartiteGraph (Fin s) (Fin t)

def commonRoots (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter (fun v => ∀ x ∈ S, G.Adj x v)

@[simp] theorem mem_commonRoots (G : SimpleGraph V) (S : Finset V) (v : V) :
    v ∈ commonRoots G S ↔ ∀ x ∈ S, G.Adj x v := by simp [commonRoots]

/-- This is an ordinary subgraph copy; internal edges in either shore are allowed. -/
def bicliqueCopy (G : SimpleGraph V) (S T : Finset V) {s t : ℕ}
    (hS : S.card = s) (hT : T.card = t)
    (hcross : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) : Copy (Biclique s t) G := by
  classical
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let eT : Fin t ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT)).symm
  let f : Fin s ⊕ Fin t → V := Sum.elim (fun i => (eS i).1) (fun j => (eT j).1)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro a b hab
    cases a with
    | inl i => cases b with
      | inl j => exact False.elim (by simp [Biclique, completeBipartiteGraph] at hab)
      | inr j => exact hcross _ (eS i).2 _ (eT j).2
    | inr i => cases b with
      | inl j => exact (hcross _ (eS j).2 _ (eT i).2).symm
      | inr j => exact False.elim (by simp [Biclique, completeBipartiteGraph] at hab)
  · intro a b hab
    cases a with
    | inl i => cases b with
      | inl j => exact congrArg Sum.inl (eS.injective (Subtype.ext hab))
      | inr j => exact ((hcross _ (eS i).2 _ (eT j).2).ne hab).elim
    | inr i => cases b with
      | inl j => exact ((hcross _ (eS j).2 _ (eT i).2).ne hab.symm).elim
      | inr j => exact congrArg Sum.inr (eT.injective (Subtype.ext hab))

theorem copy_of_commonRoots (G : SimpleGraph V) (S : Finset V) {s t : ℕ}
    (hS : S.card = s) (hT : t ≤ (commonRoots G S).card) :
    Nonempty (Copy (Biclique s t) G) := by
  classical
  obtain ⟨T,hsub,hcard⟩ := exists_subset_card_eq hT
  exact ⟨bicliqueCopy G S T hS hcard (fun x hx y hy =>
    (mem_commonRoots G S y).mp (hsub hy) x hx)⟩

theorem commonRoots_bound (G : SimpleGraph V) {s t : ℕ}
    (hfree : ¬Nonempty (Copy (Biclique s t) G))
    (S : Finset V) (hS : S.card = s) : (commonRoots G S).card ≤ t-1 := by
  have hlt : (commonRoots G S).card < t := by
    by_contra hn
    exact hfree (copy_of_commonRoots G S hS (by omega))
  omega

/-- Outgoing neighbors may be any finite sets avoiding their own vertex. -/
def localPartners (G : SimpleGraph V) (O : V → Finset V) (x v : V) : Finset V :=
  (O x).filter (G.Adj v)

def badRoots (G : SimpleGraph V) (O : V → Finset V) (k : ℕ) (x : V) : Finset V :=
  univ.filter (fun v => G.Adj x v ∧ k ≤ (localPartners G O x v).card)

/-- Finite one-hop witness count. Every exceptional actual incidence has an
actual k-subset witness, not a supplied numerical bound. -/
theorem badRoots_bound (G : SimpleGraph V) (O : V → Finset V) (hO : ∀ x, x ∉ O x)
    {k t : ℕ} (hfree : ¬Nonempty (Copy (Biclique (k+1) t) G)) (x : V) :
    (badRoots G O k x).card ≤ (t-1) * (O x).card.choose k := by
  classical
  have hcover : badRoots G O k x ⊆
      ((O x).powersetCard k).biUnion (fun Z => commonRoots G (insert x Z)) := by
    intro v hv
    obtain ⟨hxv,hk⟩ := (mem_filter.mp hv).2
    obtain ⟨Z,hZ,hcard⟩ := exists_subset_card_eq hk
    refine mem_biUnion.mpr ⟨Z,mem_powersetCard.mpr ⟨?_,hcard⟩,?_⟩
    · exact hZ.trans (filter_subset _ _)
    · apply (mem_commonRoots G _ _).mpr
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxv
      · exact ((mem_filter.mp (hZ hz)).2).symm
  calc
    _ ≤ (((O x).powersetCard k).biUnion (fun Z => commonRoots G (insert x Z))).card :=
      card_le_card hcover
    _ ≤ ∑ Z ∈ (O x).powersetCard k, (commonRoots G (insert x Z)).card := card_biUnion_le
    _ ≤ ∑ _Z ∈ (O x).powersetCard k, (t-1) := by
      apply sum_le_sum
      intro Z hZ
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hZ
      apply commonRoots_bound G hfree
      rw [card_insert_of_notMem (fun hx => hO x (hsub hx)),hcard]
    _ = _ := by simp [card_powersetCard, Nat.mul_comm]

/-- Counts ALL original ordered incidences, including both endpoint roles. -/
def exceptional (G : SimpleGraph V) (O : V → Finset V) (k : ℕ) : Finset (V × V) :=
  univ.filter (fun r => r.2 ∈ badRoots G O k r.1)

theorem exceptional_card (G : SimpleGraph V) (O : V → Finset V) (k : ℕ) :
    (exceptional G O k).card = ∑ x, (badRoots G O k x).card := by
  classical
  simp only [exceptional, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp

theorem exceptional_bound (G : SimpleGraph V) (O : V → Finset V) (hO : ∀ x, x ∉ O x)
    {k t : ℕ} (hfree : ¬Nonempty (Copy (Biclique (k+1) t) G)) :
    (exceptional G O k).card ≤ (t-1) * ∑ x, (O x).card.choose k := by
  rw [exceptional_card, mul_sum]
  exact sum_le_sum (fun x _ => badRoots_bound G O hO hfree x)

theorem exceptional_degree_bound (G : SimpleGraph V) (O : V → Finset V)
    (hO : ∀ x, x ∉ O x) {k t K : ℕ}
    (hfree : ¬Nonempty (Copy (Biclique (k+1) t) G)) (hK : ∀ x, (O x).card ≤ K) :
    (exceptional G O k).card ≤ (t-1) * Fintype.card V * K.choose k := by
  calc
    _ ≤ (t-1) * ∑ x, (O x).card.choose k := exceptional_bound G O hO hfree
    _ ≤ (t-1) * ∑ _x : V, K.choose k := Nat.mul_le_mul_left _
      (sum_le_sum (fun x _ => Nat.choose_le_choose k (hK x)))
    _ = _ := by simp [Nat.mul_assoc]

end
end Sector713
