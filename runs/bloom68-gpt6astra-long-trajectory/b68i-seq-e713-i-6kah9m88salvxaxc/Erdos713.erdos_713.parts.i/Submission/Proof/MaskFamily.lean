import Submission.Proof.MaskUniform

/-! Finite pattern families, actual intersecting-block bills, and a single
union cut. All support contexts are the original frozen finite sets. Positive
occurrence is monotone, so further actual deletions cannot create a pattern.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype Cleanup
namespace MaskCleanup
universe u v w z a
noncomputable section
open scoped Classical

/-- Fixed mathematical certificate, not a forcing assumption. Different family
members may have different mask sizes, quotient carriers, and prescribed shores. -/
structure CertifiedMask {γ : Type z} (F : SimpleGraph γ) where
  k : ℕ
  mask : LabeledMask k
  positive : Positive mask
  Base : Type u
  finiteBase : Fintype Base
  graph : SimpleGraph Base
  side : Base → Bool
  quotient : QuotientData graph side
  source : F.Copy (maskProduct graph side mask)

attribute [instance] CertifiedMask.finiteBase

/-- Every fixed finite family has one uniform threshold and one actual cut.
The pattern family and all of its data precede the host and support index type. -/
theorem finite_mask_family_cleanup {γ : Type z} (F : SimpleGraph γ)
    {τ : Type a} [Fintype τ] (P : τ → CertifiedMask.{u,z} F)
    (K μ : ℕ) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (α : Type v) [Fintype α] (ι : Type w) [Fintype ι]
      (J : SimpleGraph α) (S : ι → Finset α),
      N ≤ Fintype.card α → (J.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card α) →
      F.Free J → (∀ i, (S i).card ≤ K) → (∀ x, (incidence S x).card ≤ μ) →
      ∃ C : Finset (Sym2 α), C ⊆ J.edgeFinset ∧
        (C.card : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) ∧
        J.deleteEdges C ≤ J ∧ (J.deleteEdges C).maxDegree ≤ J.maxDegree ∧
        (∀ x, J.degree x = 0 → (J.deleteEdges C).degree x = 0) ∧
        (∀ p i j, Eligible S i j → ¬ Occurs (J.deleteEdges C) (P p).mask (S i) (S j)) := by
  let b : ℝ := Fintype.card τ + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have htheorems := fun p => uniform_positive_mask_cleanup.{u,v,w,z} F (P p).mask
    (P p).positive (P p).graph (P p).side (P p).quotient (P p).source K μ D (ε/b)
      hD (div_pos hε hb)
  choose Ns hNs using htheorems
  refine ⟨univ.sup Ns, ?_⟩
  intro α _ ι _ J S hn hd hf hK hμ
  have hcuts := fun p => hNs p α ι J S ((le_sup (mem_univ p)).trans hn) hd hf hK hμ
  choose cuts hsub hbudget hle hdeg hiso hclean using hcuts
  let C := univ.biUnion cuts
  have hCsub : C ⊆ J.edgeFinset := by
    intro e he
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp he
    exact hsub p hp
  have hCcost : (C.card : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by
    have hcard : (C.card : ℝ) ≤ ∑ p : τ, ((cuts p).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := (univ : Finset τ)) (t := cuts))
    have hsum := sum_le_sum (fun p (_ : p ∈ (univ : Finset τ)) => hbudget p)
    have hsum' : (∑ p : τ, ((cuts p).card : ℝ)) ≤
        (Fintype.card τ : ℝ) * (ε/b * (Fintype.card α : ℝ) ^ (3/2 : ℝ)) := by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using hsum
    have heq : b * (ε/b * (Fintype.card α : ℝ) ^ (3/2 : ℝ)) =
        ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by field_simp
    have hnonneg : 0 ≤ ε/b * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by positivity
    dsimp [b] at heq
    nlinarith
  obtain ⟨hCJ,hCd,hCi⟩ := cut_properties J C
  refine ⟨C,hCsub,hCcost,hCJ,hCd,hCi,?_⟩
  intro p i j hel ho
  have hCp : (cuts p : Set (Sym2 α)) ⊆ C := by
    intro e he
    exact mem_biUnion.mpr ⟨p,mem_univ _,he⟩
  exact hclean p i j hel (occurs_mono (J.deleteEdges_anti hCp) ho)

/-- Includes self-pairs and repeated supports. Empty supports never intersect. -/
def intersectingPairs {α : Type v} {ι : Type w} [Fintype ι]
    (S : ι → Finset α) : Finset (ι × ι) :=
  univ.filter (fun p => ¬ Disjoint (S p.1) (S p.2))

/-- Every intersecting ordered pair shares an actual vertex. Charging it to
all possible shared vertices only overcounts: at most `μ² n` pairs. -/
theorem intersectingPairs_card {α : Type v} {ι : Type w} [Fintype α] [Fintype ι]
    (S : ι → Finset α) (μ : ℕ) (hμ : ∀ x, (incidence S x).card ≤ μ) :
    (intersectingPairs S).card ≤ μ^2 * Fintype.card α := by
  have hsub : intersectingPairs S ⊆ univ.biUnion (fun x : α => incidence S x ×ˢ incidence S x) := by
    intro p hp
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_product.mpr
      ⟨(mem_incidence S x p.1).mpr hx,(mem_incidence S x p.2).mpr hy⟩⟩
  calc
    _ ≤ (univ.biUnion (fun x : α => incidence S x ×ˢ incidence S x)).card := card_le_card hsub
    _ ≤ ∑ x : α, (incidence S x ×ˢ incidence S x).card := card_biUnion_le
    _ ≤ ∑ _x : α, μ^2 := by
      apply sum_le_sum
      intro x _
      simpa only [card_product, pow_two] using Nat.mul_le_mul (hμ x) (hμ x)
    _ = μ^2 * Fintype.card α := by simp [Nat.mul_comm]

/-- An ACTUAL physical block cut with a linear bill for every bounded-incidence
bounded-size support family; no H-ball geometry is necessary. -/
theorem intersecting_block_bill {α : Type v} {ι : Type w} [Fintype α] [Fintype ι]
    (J : SimpleGraph α) (S : ι → Finset α) (K μ : ℕ)
    (hK : ∀ i, (S i).card ≤ K) (hμ : ∀ x, (incidence S x).card ≤ μ) :
    (blockCut J S (intersectingPairs S)).card ≤ (K^2 * μ^2) * Fintype.card α := by
  exact (blockCut_card J S _ K hK).trans (by
    simpa only [Nat.mul_assoc] using
      (Nat.mul_le_mul_left (K^2) (intersectingPairs_card S μ hμ)))

/-- One cut for a finite family, also emptying EVERY intersecting-support block.
The conclusion excludes arbitrary-enumeration positive occurrences for ALL
ordered pairs, and retains the original carrier, isolates, and degree cap. -/
theorem finite_family_cleanup_with_intersections {γ : Type z} (F : SimpleGraph γ)
    {τ : Type a} [Fintype τ] (P : τ → CertifiedMask.{u,z} F)
    (K μ : ℕ) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (α : Type v) [Fintype α] (ι : Type w) [Fintype ι]
      (J : SimpleGraph α) (S : ι → Finset α),
      N ≤ Fintype.card α → (J.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card α) →
      F.Free J → (∀ i, (S i).card ≤ K) → (∀ x, (incidence S x).card ≤ μ) →
      ∃ C : Finset (Sym2 α), C ⊆ J.edgeFinset ∧
        (C.card : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) ∧
        J.deleteEdges C ≤ J ∧ (J.deleteEdges C).maxDegree ≤ J.maxDegree ∧
        (∀ x, J.degree x = 0 → (J.deleteEdges C).degree x = 0) ∧
        (∀ p i j, ¬ Occurs (J.deleteEdges C) (P p).mask (S i) (S j)) ∧
        (∀ i j, ¬ Disjoint (S i) (S j) →
          ∀ x ∈ S i, ∀ y ∈ S j, ¬ (J.deleteEdges C).Adj x y) := by
  obtain ⟨N₀,hN₀⟩ := finite_mask_family_cleanup F P K μ D (ε/2) hD (half_pos hε)
  obtain ⟨N₁,_,hN₁⟩ := linear_bill_absorption (K^2*μ^2) ε hε
  refine ⟨max N₀ N₁, ?_⟩
  intro α _ ι _ J S hn hd hf hK hμ
  obtain ⟨C₀,hsub₀,hcost₀,_,_,_,hclean⟩ := hN₀ α ι J S
    ((le_max_left _ _).trans hn) hd hf hK hμ
  let C₁ := blockCut J S (intersectingPairs S)
  let C := C₀ ∪ C₁
  have hsub₁ := blockCut_subset J S (intersectingPairs S)
  have hcost₁ : (C₁.card : ℝ) ≤ (ε/2) * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by
    have hlin := hN₁ (Fintype.card α) ((le_max_right _ _).trans hn)
    have hb : (C₁.card : ℝ) ≤ (K^2*μ^2 : ℕ) * (Fintype.card α : ℝ) := by
      exact_mod_cast intersecting_block_bill J S K μ hK hμ
    exact hb.trans hlin
  have hcost : (C.card : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by
    have hb : (C.card : ℝ) ≤ (C₀.card : ℝ) + (C₁.card : ℝ) := by
      exact_mod_cast card_union_le C₀ C₁
    linarith
  have hle₀ : J.deleteEdges C ≤ J.deleteEdges C₀ := J.deleteEdges_anti (by
    intro e he; exact mem_union_left _ he)
  have hle₁ : J.deleteEdges C ≤ J.deleteEdges C₁ := J.deleteEdges_anti (by
    intro e he; exact mem_union_right _ he)
  have hempty : ∀ i j, ¬ Disjoint (S i) (S j) →
      ∀ x ∈ S i, ∀ y ∈ S j, ¬ (J.deleteEdges C).Adj x y := by
    intro i j hij x hx y hy hxy
    exact blockCut_kills J S (intersectingPairs S) i j
      (mem_filter.mpr ⟨mem_univ _,hij⟩) x y hx hy (hle₁ hxy)
  obtain ⟨hle,hdeg,hiso⟩ := cut_properties J C
  refine ⟨C,union_subset hsub₀ hsub₁,hcost,hle,hdeg,hiso,?_,hempty⟩
  intro p i j ho
  by_cases hdis : Disjoint (S i) (S j)
  · by_cases hij : i = j
    · subst j
      obtain ⟨x,hx,_,_,_⟩ := occurs_has_edge (P p).positive ho
      exact disjoint_left.mp hdis hx hx
    · exact hclean p i j ⟨hij,hdis⟩ (occurs_mono hle₀ ho)
  · exact no_occurs_of_empty_block (P p).positive (hempty i j hdis) ho

end
end MaskCleanup
