import Submission.Proof.ThresholdPhysical

/-! Root-to-middle deletion of every still-rooted induced path of the SAME
external graph B. Ordered endpoint pairs are deliberately overcounted; this
only weakens the price to n K² U. Original isolated vertices are untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph
open scoped Classical
namespace InitialThreshold
noncomputable section
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

/-- Induced B-paths with specified middle, using ordered distinct endpoints. -/
def pathEndpoints (B : SimpleGraph V) (b : V) : Finset (V × V) :=
  ((B.neighborFinset b).product (B.neighborFinset b)).filter
    fun p => p.1 ≠ p.2 ∧ ¬B.Adj p.1 p.2

@[simp] lemma mem_pathEndpoints (B : SimpleGraph V) (b a c : V) :
    (a,c) ∈ pathEndpoints B b ↔
      B.Adj b a ∧ B.Adj b c ∧ a ≠ c ∧ ¬B.Adj a c := by
  simp [pathEndpoints, and_assoc]

lemma pathEndpoints_card (B : SimpleGraph V) (b : V) {K : ℕ}
    (hK : B.degree b ≤ K) : (pathEndpoints B b).card ≤ K^2 := by
  calc
    _ ≤ ((B.neighborFinset b).product (B.neighborFinset b)).card := card_filter_le _ _
    _ = (B.degree b)^2 := by simp [pow_two]
    _ ≤ _ := Nat.pow_le_pow_left hK 2

/-- All roots seeing the three vertices of this fixed external induced path. -/
def pathRoots (J : SimpleGraph V) (b : V) (p : V × V) : Finset V :=
  (Sector713.roots J s(p.1,p.2)).filter (J.Adj b)

/-- The union of literal root-to-middle edges, not a cut in an auxiliary model. -/
def pathCut (J B : SimpleGraph V) : Finset (Sym2 V) :=
  univ.biUnion fun b => (pathEndpoints B b).biUnion fun p =>
    (pathRoots J b p).image fun r => s(r,b)

lemma pathCut_subset (J B : SimpleGraph V) : pathCut J B ⊆ J.edgeFinset := by
  intro e he
  obtain ⟨b,_,he⟩ := mem_biUnion.mp he
  obtain ⟨p,_,he⟩ := mem_biUnion.mp he
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  exact mem_edgeFinset.mpr (mem_filter.mp hr).2.symm

lemma pathRoots_le_codegree (J : SimpleGraph V) (b a c : V) (hne : a ≠ c) :
    (pathRoots J b (a,c)).card ≤ Gibbs713.codegree J a c := by
  calc
    _ ≤ (Sector713.roots J s(a,c)).card := card_filter_le _ _
    _ = _ := pairCodegree_eq J hne

/-- Only the codegrees of endpoints of fixed induced B-paths need a cap. -/
def PathCap (J B : SimpleGraph V) (U : ℝ) : Prop :=
  ∀ b a c, B.Adj b a → B.Adj b c → a ≠ c → ¬B.Adj a c →
    (Gibbs713.codegree J a c : ℝ) ≤ U

lemma pathCut_cost (J B : SimpleGraph V) {K : ℕ} {U : ℝ} (hU : 0 ≤ U)
    (hB : ∀ b, B.degree b ≤ K) (hcap : PathCap J B U) :
    ((pathCut J B).card : ℝ) ≤ (Fintype.card V : ℝ) * (K : ℝ)^2 * U := by
  have hC : (pathCut J B).card ≤
      ∑ b : V, ∑ p ∈ pathEndpoints B b, (pathRoots J b p).card := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro b _
    exact card_biUnion_le.trans (sum_le_sum (fun p _ => card_image_le))
  have hCR : ((pathCut J B).card : ℝ) ≤
      ∑ b : V, ∑ p ∈ pathEndpoints B b, ((pathRoots J b p).card : ℝ) := by
    exact_mod_cast hC
  calc
    _ ≤ _ := hCR
    _ ≤ ∑ b : V, ∑ _p ∈ pathEndpoints B b, U := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      rintro ⟨a,c⟩ hp
      obtain ⟨hba,hbc,hac,hnac⟩ := (mem_pathEndpoints B b a c).mp hp
      exact (Nat.cast_le.mpr (pathRoots_le_codegree J b a c hac)).trans
        (hcap b a c hba hbc hac hnac)
    _ ≤ ∑ _b : V, (K : ℝ)^2 * U := by
      apply sum_le_sum
      intro b _
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hU
      exact_mod_cast pathEndpoints_card B b (hB b)
    _ = _ := by simp [mul_assoc]

/-- No rooted induced B-P3 survives. Expanding equality-plus-adjacency gives
exactly ActualContext.LocallyClustered, not a surrogate cluster predicate. -/
theorem pathCut_clustered (J B : SimpleGraph V) :
    ActualContext.LocallyClustered (J.deleteEdges (pathCut J B)) B := by
  intro r a b c hra hrb hrc hab hbc
  rcases hab with hab | hab
  · subst b
    exact hbc
  rcases hbc with hbc | hbc
  · subst c
    exact Or.inr hab
  by_cases hac : a = c
  · exact Or.inl hac
  by_cases hacB : B.Adj a c
  · exact Or.inr hacB
  exfalso
  have hpath : (a,c) ∈ pathEndpoints B b :=
    (mem_pathEndpoints B b a c).mpr ⟨hab.symm,hbc,hac,hacB⟩
  have hroot : r ∈ pathRoots J b (a,c) := by
    apply mem_filter.mpr
    refine ⟨(Sector713.mem_roots _ _ _).mpr ?_, ?_⟩
    · exact (Sector713.isWedge_mk J a c r).mpr ⟨hac,
        (J.deleteEdges_le _ hra).symm, (J.deleteEdges_le _ hrc).symm⟩
    · exact (J.deleteEdges_le _ hrb).symm
  have hcut : s(r,b) ∈ pathCut J B :=
    mem_biUnion.mpr ⟨b,mem_univ _,mem_biUnion.mpr
      ⟨(a,c),hpath,mem_image.mpr ⟨r,hroot,rfl⟩⟩⟩
  exact ((SimpleGraph.deleteEdges_adj).mp hrb).2 hcut

/-- Constructive finite cleanup with the explicit physical union above. -/
theorem paid_path_cleanup (J B : SimpleGraph V) {K : ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hB : ∀ b, B.degree b ≤ K) (hcap : PathCap J B U) :
    ∃ C : Finset (Sym2 V), C ⊆ J.edgeFinset ∧
      (C.card : ℝ) ≤ (Fintype.card V : ℝ) * (K : ℝ)^2 * U ∧
      ActualContext.LocallyClustered (J.deleteEdges C) B :=
  ⟨pathCut J B, pathCut_subset J B, pathCut_cost J B hU hB hcap,
    pathCut_clustered J B⟩

end
end InitialThreshold
