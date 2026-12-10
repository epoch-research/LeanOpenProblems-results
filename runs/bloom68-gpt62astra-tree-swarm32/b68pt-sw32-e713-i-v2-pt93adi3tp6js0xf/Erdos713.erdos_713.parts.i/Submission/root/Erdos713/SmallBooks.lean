import Submission.Erdos713.BookScales
import Submission.Erdos713.QuotEntry

/-! The link-to-bags estimate with the thresholds in their order of choice. -/
open Finset SimpleGraph
open scoped BigOperators Classical
namespace Lac713.Stability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A quotient with plane-like degrees and pair counts, carried by almost complete rectangles
in the original graph. Indices form a finset of pivots in `V`. -/
def Bags (G : SimpleGraph V) (M t q : ℕ) : Prop :=
  let e := (M:ℝ)⁻¹
  ∃ I : Finset V, ∃ B : I→Finset V, ∃ Q : SimpleGraph I, ∃ _ : DecidableRel Q.Adj,
    (Pairwise fun i j => Disjoint (B i) (B j)) ∧
    (1-4*e)*(Fintype.card V:ℝ) ≤ ((univ.biUnion B).card:ℝ) ∧
    (∀ i, (1-16*e)*(t:ℝ) ≤ (B i).card) ∧ (∀ i, ((B i).card:ℝ) ≤ (1+64*e)*t) ∧
    QuotScaleResult Q q (1000*e) ∧ (∀ i, (Q.degree i:ℝ) ≤ (1+640*e)*q) ∧
    ∀ i j, Q.Adj i j → 1-64*e ≤ rectDensity G (B i) (B j)

/-- Fix a tolerance and a large enough multiple `t`. For **all** sufficiently large `q`,
a graph at the critical volume on `tq²` vertices whose strict books all have size at most
`(2+ν)t` admits `Bags`. -/
theorem bags_of_small_books (M : ℕ) (hM : 10000≤M) :
    ∃ ν : ℝ, 0<ν ∧ ν = ((M:ℝ)⁻¹)^200/2 ∧ ∃ T : ℕ, ∀ t : ℕ, T≤t → M^20 ∣ t →
      ∃ q₀ : ℕ, ∀ q : ℕ, q₀≤q → ∀ (G : SimpleGraph (Fin (t*q^2))) [DecidableRel G.Adj],
      (∀ x y, G.Adj x y → ∀ {r : ℕ} (B : LinkBook G x y r), B.Strict → (r:ℝ) ≤ (2+ν)*t) →
      (1-ν)*(Fintype.card (Fin (t*q^2)):ℝ)*((t:ℝ)*q) ≤ degSum G → Bags G M t q := by
  obtain ⟨ν,hν,hνe,T,hT⟩ := book_scales M (by omega)
  refine ⟨ν,hν,hνe,T,?_⟩
  intro t ht hdiv
  obtain ⟨u,hu⟩ := hdiv
  let b : ℕ := ⌊(2+ν)*(t:ℝ)⌋₊
  obtain h := hT t ht
  obtain ⟨q₀,hq₀⟩ := h.planes
  refine ⟨q₀,?_⟩
  intro q hq G instG books vol
  obtain ⟨hqm,hqL,hl⟩ := hq₀ q hq
  have hu' : 0<u := by
    by_contra! hh
    have hz : u=0 := by omega
    exact h.pos_t.ne' (by simp [hu,hz])
  apply quotient_of_links G ((M:ℝ)⁻¹) rfl hM hqm hu' hu (Fintype.card_fin _) h.hall hqL
  · intro x y hxy hx
    rcases hx with ⟨B, hB⟩
    have hf : b+1≤b := h.round_le _ (books _ _ hxy B hB)
    omega
  · exact h.budget
  · exact h.lost
  · exact hl
  · simpa only [← hνe] using vol

end Lac713.Stability
