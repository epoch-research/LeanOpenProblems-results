import Submission.RootedAnchoredBalance
import Submission.BalancedAllocation
import Submission.BalancedUnion

/-!
# Ordinary balance implies balance of the root-aware anchored subdivision

The canonical cross-edge enumeration transports the ordinary graph balance
inequalities to the finite Hall inequalities. Fractional Hall then supplies the
endpoint allocation required by `RootedAnchored.balanced_of_allocation`.
No independence hypothesis on the old roots is needed for this transport.
The public graph interfaces preserve the caller's decidability instances; the
calls to the canonical balance and count lemmas normalize those instances.
-/

open Function Finset SimpleGraph
open scoped Classical

namespace Erdos571.RootedAnchored

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Forget the nonroot membership certificate of an old vertex. -/
def oldNonrootEmbedding (R : Set (A ⊕ B)) : OldNonroot R ↪ (A ⊕ B) :=
  Function.Embedding.subtype (fun v => v ∉ R)

/-- Forget the canonical orientation and edge-membership certificate of an old edge. -/
def oldEdgeEmbedding (F : SimpleGraph (A ⊕ B)) : AnchoredPaths.Edge F ↪ Sym2 (A ⊕ B) :=
  (AnchoredPaths.edgeEmbedding F).trans (Function.Embedding.subtype (fun e => e ∈ F.edgeSet))

/-- The old nonroot indices enumerate precisely the complement of the old roots. -/
theorem map_oldNonrootEmbedding [Fintype A] [Fintype B] (R : Set (A ⊕ B)) :
    Finset.univ.map (oldNonrootEmbedding R) = Finset.univ \ R.toFinset := by
  ext v
  simp [oldNonrootEmbedding]

omit [DecidableEq A] [DecidableEq B] in
/-- With no within-side edges, the canonical old edges enumerate all graph edges. -/
theorem map_oldEdgeEmbedding [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj]
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) :
    Finset.univ.map (oldEdgeEmbedding F) = F.edgeFinset := by
  ext e
  constructor
  · intro he
    obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (AnchoredPaths.edgeEmbedding F d).prop
  · intro he
    let e' : F.edgeSet := ⟨e, SimpleGraph.mem_edgeFinset.mp he⟩
    obtain ⟨d, hd⟩ := (AnchoredPaths.edgeEquiv F hA hB).surjective e'
    exact Finset.mem_map.mpr ⟨d, Finset.mem_univ _, congrArg Subtype.val hd⟩

/-- The old nonroot type and the ordinary nonroot finset have the same cardinality. -/
theorem card_oldNonroots [Fintype A] [Fintype B] (R : Set (A ⊕ B)) :
    Fintype.card (OldNonroot R) = (Finset.univ \ R.toFinset).card := by
  rw [← map_oldNonrootEmbedding R, Finset.card_map, Finset.card_univ]

omit [DecidableEq A] [DecidableEq B] in
/-- The old cross-edge type has exactly the ordinary graph edge count. -/
theorem card_oldEdges [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj]
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) :
    Fintype.card (AnchoredPaths.Edge F) = F.edgeFinset.card := by
  simpa only [SimpleGraph.card_edgeSet] using
    Fintype.card_congr (AnchoredPaths.edgeEquiv F hA hB)

/-- Incidence-filter cardinality agrees with the ordinary touching-edge cardinality. -/
theorem old_incidence_card [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj] (R : Set (A ⊕ B))
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) (S : Finset (OldNonroot R)) :
    (Finset.univ.filter (fun e => ∃ a ∈ S,
      AnchoredBalance.Incidence (oldLeft F R) (oldRight F R) a e)).card =
        (BalancedUnion.touching F.edgeFinset (S.map (oldNonrootEmbedding R))).card := by
  have hi (e : AnchoredPaths.Edge F) :
      (∃ v ∈ S.map (oldNonrootEmbedding R), v ∈ oldEdgeEmbedding F e) ↔
        ∃ a ∈ S, AnchoredBalance.Incidence (oldLeft F R) (oldRight F R) a e := by
    constructor
    · rintro ⟨v, hv, hve⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
      exact ⟨a, ha, (old_incidence_iff F R a e).mpr hve⟩
    · rintro ⟨a, ha, hae⟩
      exact ⟨a.val, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
        (old_incidence_iff F R a e).mp hae⟩
  rw [← map_oldEdgeEmbedding F hA hB, BalancedUnion.touching,
    Finset.filter_map, Finset.card_map]
  simp only [Function.comp_def, hi]

/-- Ordinary graph balance, with the exact total counts, is the fractional Hall condition. -/
theorem old_hall_of_hasDensity [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj] (R : Set (A ⊕ B)) (a b : ℕ)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (ha : (Finset.univ \ R.toFinset).card = a) (hb : F.edgeFinset.card = b)
    (hF : BalancedUnion.HasDensity a b R.toFinset Finset.univ F.edgeFinset) :
    ∀ S : Finset (OldNonroot R),
      Fintype.card (AnchoredPaths.Edge F) * S.card ≤
        Fintype.card (OldNonroot R) * (Finset.univ.filter (fun e => ∃ v ∈ S,
          AnchoredBalance.Incidence (oldLeft F R) (oldRight F R) v e)).card := by
  intro S
  have hS : S.map (oldNonrootEmbedding R) ⊆ Finset.univ \ R.toFinset := by
    rw [← map_oldNonrootEmbedding R]
    exact Finset.map_subset_map.mpr (Finset.subset_univ S)
  rw [card_oldEdges F hA hB, hb, card_oldNonroots R, ha,
    old_incidence_card F R hA hB S]
  simpa only [Finset.card_map] using hF (S.map (oldNonrootEmbedding R)) hS

/-- An ordinary balanced rooted graph admits the old endpoint allocation used by
root-aware anchored subdivision. Positivity of the exact nonroot count is the
only nonemptiness assumption; root independence is not an additional premise. -/
noncomputable def allocation_of_hasDensity [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj] (R : Set (A ⊕ B)) (a b : ℕ)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (ha : (Finset.univ \ R.toFinset).card = a) (hb : F.edgeFinset.card = b)
    (ha_pos : 0 < a)
    (hF : BalancedUnion.HasDensity a b R.toFinset Finset.univ F.edgeFinset) :
    AnchoredBalance.Allocation (oldLeft F R) (oldRight F R) ((b : ℚ) / a) := by
  have ha' : Fintype.card (OldNonroot R) = a := (card_oldNonroots R).trans ha
  letI : Nonempty (OldNonroot R) := Fintype.card_pos_iff.mp (by simpa only [ha'] using ha_pos)
  have hex := Erdos571.exists_fractional_allocation
    (AnchoredBalance.Incidence (oldLeft F R) (oldRight F R))
    (old_hall_of_hasDensity F R a b hA hB ha hb hF)
  let w := Classical.choose hex
  have hw := Classical.choose_spec hex
  refine AnchoredBalance.Allocation.ofFractional w hw.1 hw.2.1 ?_ hw.2.2.2
    (old_endpoints_no_loop F R)
  intro v
  simpa only [card_oldEdges F hA hB, hb, ha'] using hw.2.2.1 v

/-- The transformed allocation density is the ratio of the transformed counts. -/
theorem density_of_card_ratio (a b k : ℕ) (ha : 0 < a) :
    AnchoredBalance.density ((b : ℚ) / a) k =
      (((k + 1) * b + a : ℕ) : ℚ) / (a + k * b : ℕ) := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
  have habQ : (a : ℚ) + k * b ≠ 0 := by positivity
  unfold AnchoredBalance.density
  push_cast
  field_simp
  ring

/-- Ordinary graph balance directly implies the expected rooted anchored balance.
The exact old counts and their positive nonroot denominator are explicit. -/
theorem hasDensity_of_hasDensity [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj] (R : Set (A ⊕ B)) (a b : ℕ)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (ha : (Finset.univ \ R.toFinset).card = a) (hb : F.edgeFinset.card = b)
    (ha_pos : 0 < a)
    (hF : BalancedUnion.HasDensity a b R.toFinset Finset.univ F.edgeFinset) (k : ℕ) :
    BalancedUnion.HasDensity (a + k * b) ((k + 1) * b + a)
      (rootSet F R k).toFinset Finset.univ (graph F R k).edgeFinset := by
  cases Subsingleton.elim (inferInstance : DecidableEq A)
    (fun x y => Classical.propDecidable (x = y))
  cases Subsingleton.elim (inferInstance : DecidableEq B)
    (fun x y => Classical.propDecidable (x = y))
  cases Subsingleton.elim (inferInstance : DecidableRel F.Adj)
    (fun x y => Classical.propDecidable (F.Adj x y))
  let alloc := allocation_of_hasDensity F R a b hA hB ha hb ha_pos hF
  have hρ : 0 ≤ (b : ℚ) / a := by positivity
  intro X hX
  have h := balanced_of_allocation F R alloc hρ k X hX
  rw [density_of_card_ratio a b k ha_pos, div_mul_eq_mul_div] at h
  have hd : (0 : ℚ) < (a + k * b : ℕ) := by
    exact_mod_cast lt_of_lt_of_le ha_pos (Nat.le_add_right a (k * b))
  have hQ : ((((k + 1) * b + a : ℕ) : ℚ) * X.card) ≤
      ((a + k * b : ℕ) : ℚ) *
        (BalancedUnion.touching (graph F R k).edgeFinset X).card := by
    convert! (div_le_iff₀ hd).mp h using 1
    simp only [mul_comm, BalancedUnion.touching]
    congr 8
  exact_mod_cast hQ

/-- The exact transformed edge count, written in terms of ordinary old counts. -/
theorem card_edges_of_counts [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj] (R : Set (A ⊕ B)) (a b : ℕ)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (ha : (Finset.univ \ R.toFinset).card = a) (hb : F.edgeFinset.card = b) (k : ℕ) :
    (graph F R k).edgeFinset.card = (k + 1) * b + a := by
  cases Subsingleton.elim (inferInstance : DecidableEq A)
    (fun x y => Classical.propDecidable (x = y))
  cases Subsingleton.elim (inferInstance : DecidableEq B)
    (fun x y => Classical.propDecidable (x = y))
  cases Subsingleton.elim (inferInstance : DecidableRel F.Adj)
    (fun x y => Classical.propDecidable (F.Adj x y))
  rw [card_edges, card_oldEdges F hA hB, card_oldNonroots R, ha, hb, Nat.mul_comm]

/-- The exact transformed nonroot count, written in terms of ordinary old counts. -/
theorem card_nonroots_of_counts [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj] (R : Set (A ⊕ B)) (a b : ℕ)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (ha : (Finset.univ \ R.toFinset).card = a) (hb : F.edgeFinset.card = b) (k : ℕ) :
    (Finset.univ \ (rootSet F R k).toFinset).card = a + k * b := by
  cases Subsingleton.elim (inferInstance : DecidableEq A)
    (fun x y => Classical.propDecidable (x = y))
  cases Subsingleton.elim (inferInstance : DecidableEq B)
    (fun x y => Classical.propDecidable (x = y))
  cases Subsingleton.elim (inferInstance : DecidableRel F.Adj)
    (fun x y => Classical.propDecidable (F.Adj x y))
  rw [card_nonroots, card_oldEdges F hA hB, card_oldNonroots R, ha, hb, Nat.mul_comm]

/-- Balance at the exact graph density is preserved by root-aware anchoring and
subdivision, stated using only the ordinary old and new graph cardinalities. -/
theorem hasDensity_cards [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj] (R : Set (A ⊕ B))
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hpos : 0 < (Finset.univ \ R.toFinset).card)
    (hF : BalancedUnion.HasDensity (Finset.univ \ R.toFinset).card F.edgeFinset.card
      R.toFinset Finset.univ F.edgeFinset) (k : ℕ) :
    BalancedUnion.HasDensity (Finset.univ \ (rootSet F R k).toFinset).card
      (graph F R k).edgeFinset.card (rootSet F R k).toFinset Finset.univ
      (graph F R k).edgeFinset := by
  rw [card_nonroots_of_counts F R _ _ hA hB rfl rfl k,
    card_edges_of_counts F R _ _ hA hB rfl rfl k]
  exact hasDensity_of_hasDensity F R _ _ hA hB rfl rfl hpos hF k

/-- Finset-root specialization for the rooted-bipartite framework record. -/
theorem hasDensity_finset [Fintype A] [Fintype B]
    (F : SimpleGraph (A ⊕ B)) [DecidableRel F.Adj] (R : Finset (A ⊕ B))
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hpos : 0 < (Finset.univ \ R).card)
    (hF : BalancedUnion.HasDensity (Finset.univ \ R).card F.edgeFinset.card
      R Finset.univ F.edgeFinset) (k : ℕ) :
    BalancedUnion.HasDensity (Finset.univ \ (rootSet F (R : Set (A ⊕ B)) k).toFinset).card
      (graph F (R : Set (A ⊕ B)) k).edgeFinset.card
      (rootSet F (R : Set (A ⊕ B)) k).toFinset Finset.univ
      (graph F (R : Set (A ⊕ B)) k).edgeFinset := by
  apply hasDensity_cards F (R : Set (A ⊕ B)) hA hB _ _ k
  · simpa using hpos
  · simpa using hF

end Erdos571.RootedAnchored
