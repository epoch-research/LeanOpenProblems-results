import Submission.Wire713.MarkedCut
import Submission.Wire713.ProductiveBook
import Submission.Wire713.BookMoment
import Submission.Wire713.ReadyCut
import Submission.Wire713.FailedBooks

/-! Finite cleaning from a cutoff for oriented cuts and exclusion of ready cuts
with fresh books. All estimates refer to subgraphs on the original vertex type. -/

open Finset SimpleGraph
noncomputable section
namespace Wire713.Clean.MarkedCutAudit
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
theorem finite_bridge {r b t T M : ℕ} {L : ℝ} (hT : b + 2 * t ≤ T)
    (hn : (2 * b + 1) ^ 2 ≤ Fintype.card V)
    (hM : productiveCutoff T t b (2 * ((T : ℝ) + 1)) ≤ M)
    (hforce : ∀ H ≤ G, ∀ A₀ B₀ : Finset V, Disjoint A₀ B₀ → L < (cutCount H A₀ B₀ : ℝ) →
      ∃ A ⊆ A₀, ∃ B ⊆ B₀, Ready H A B r b)
    (hexcl : ∀ H ≤ G, ∀ A B : Finset V,
      (∀ x ∈ A, ∀ S : Finset V, S.card ≤ b → FreshBook H t x S) → ¬ Ready H A B r b) :
    ∃ H ≤ G, Blocked H T ∧
      (∀ x y, H.Adj x y → (partners H M x y).card ≤ t) ∧
      (∀ v, (H.degree v : ℝ) ≤ (2 * ((T : ℝ) + 1)) * Real.sqrt (Fintype.card V)) ∧
      (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 6 * L + (b : ℝ) * Fintype.card V +
        (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) + (⌈Real.sqrt (Fintype.card V)⌉₊ : ℝ) * Fintype.card V := by
  classical
  let n := Fintype.card V
  let K := ⌈Real.sqrt n⌉₊
  let U := looseGraph G T
  have hu : U ≤ G := looseGraph_le G T
  have hU : Blocked U T := blocked_looseGraph G T
  have mark := markedEdges_le_of_no_ready G T b (hforce G le_rfl) (by
    intro A B hs
    apply hexcl G le_rfl A B
    intro x hx S hS
    obtain ⟨y, hy, he, hstrong⟩ := hs x hx S hS
    exact freshBook_of_strong G hstrong he hy hS hT)
  have partition : (U.edgeFinset.card : ℝ) + (markedGraph G T).edgeFinset.card = G.edgeFinset.card := by
    exact_mod_cast loose_add_marked G T
  obtain ⟨D, hd, htrim, hdeg⟩ := blocked_truncate U hU
  have hdG : D ≤ G := hd.trans hu
  have hblock : Blocked D T := blocked_mono hd hU
  let P := univ.filter (productive D M t K)
  have hK : ∀ x ∉ P, (badChoices D M t x).card < K := by
    intro x hx
    exact Nat.lt_of_not_ge fun hp ↦ hx (mem_filter.mpr ⟨mem_univ _, hp⟩)
  have hclean := eraseBad_cost_of_no_ready D P M t K (hforce D hdG) (by
    intro A ha B _
    apply hexcl D hdG A B
    intro x hx S hS
    exact freshBook_of_productive_sqrt D hn hM hblock hdeg (mem_filter.mp (ha hx)).2 hS) hK
  let H := eraseBad D P M t
  have hH : H ≤ D := eraseBad_le D P M t
  refine ⟨H, hH.trans hdG, blocked_mono hH hblock, fun x y hxy ↦ eraseBad_partner_cap D hxy,
    fun v ↦ (show (H.degree v : ℝ) ≤ D.degree v by exact_mod_cast degree_le_of_le (v := v) hH).trans (hdeg v), ?_⟩
  change (D.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 4 * L + (K : ℝ) * Fintype.card V at hclean
  change (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 6 * L + (b : ℝ) * Fintype.card V +
    (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) + (K : ℝ) * Fintype.card V
  linarith

end Wire713.Clean.MarkedCutAudit
